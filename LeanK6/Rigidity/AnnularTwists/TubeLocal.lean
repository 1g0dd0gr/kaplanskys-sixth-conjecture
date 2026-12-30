/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.Rigidity.AnnularTwists.Dehn
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval ContDiff

namespace Tube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure RegularAt (f : E → ℂ) (x : E) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  nonsingular : Function.Injective (fderiv ℝ f x)

namespace RegularAt

variable [FiniteDimensional ℝ E] {f : E → ℂ} {x : E}

theorem nearby (h : RegularAt f x) (d : ContDiff ℝ ∞ f) :
    ∀ᶠ y in 𝓝 x, RegularAt f y := by
  have a : ∀ᶠ y in 𝓝 x, Function.Injective (fderiv ℝ f y) :=
    (d.continuous_fderiv (by simp)).continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds h.nonsingular)
  exact a.mono fun _ hy => ⟨d.contDiffAt,hy⟩

theorem onto (h : RegularAt f x) (r : Module.finrank ℝ E = 2) :
    Function.Surjective (fderiv ℝ f x) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ f x).toLinearMap) (r.trans Complex.finrank_real_complex.symm)).mp h.nonsingular

theorem inverse (h : RegularAt f x) (r : Module.finrank ℝ E = 2) :
    ∃ g : ℂ → E, ContDiffAt ℝ ∞ g (f x) ∧ (∀ᶠ y in 𝓝 x, g (f y) = y) ∧
      ∀ᶠ v in 𝓝 (f x), f (g v) = v := by
  let := FiniteDimensional.completeSpace ℝ E
  let L := (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap
    ⟨h.nonsingular,h.onto r⟩).toContinuousLinearEquiv
  have d : HasFDerivAt f (L : E →L[ℝ] ℂ) x := (h.smooth.differentiableAt (by simp)).hasFDerivAt
  have k := h.smooth.hasStrictFDerivAt d (by simp)
  exact ⟨_,h.smooth.to_localInverse d (by simp),k.eventually_left_inverse,k.eventually_right_inverse⟩

theorem through (h : RegularAt f x) (r : Module.finrank ℝ E = 2)
    {u : E → ℂ} (a : RegularAt u x) {v : ℂ → ℂ} (e : v ∘ u =ᶠ[𝓝 x] f) :
    RegularAt v (u x) := by
  obtain ⟨g,d,gi,ig⟩ := a.inverse r
  have c : Tendsto g (𝓝 (u x)) (𝓝 x) := by
    simpa only [gi.self_of_nhds] using d.continuousAt.tendsto
  have b : ContDiffAt ℝ ∞ v (u x) := by
    have b' : ContDiffAt ℝ ∞ f (g (u x)) := gi.self_of_nhds.symm ▸ h.smooth
    refine (b'.comp _ d).congr_of_eventuallyEq ?_
    filter_upwards [ig,c.eventually e] with w hw h'
    exact (congrArg v hw.symm).trans h'
  refine ⟨b,?_⟩
  have i := h.nonsingular
  rw [← e.fderiv_eq,fderiv_comp x (b.differentiableAt (by simp))
    (a.smooth.differentiableAt (by simp))] at i
  intro z w ez
  obtain ⟨z,rfl⟩ := a.onto r z
  obtain ⟨w,rfl⟩ := a.onto r w
  exact congrArg _ (i ez)

end RegularAt

theorem product_rank : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]

theorem by_columns {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    {t s c d : ℝ} {v : ℂ} (hv : v ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (a : HasDerivAt (fun y => f (y,s)) (c • v) t)
    (b : HasDerivAt (fun y => f (t,y)) (d • (-Complex.I * v)) s) :
    RegularAt f (t,s) := by
  refine ⟨hf.contDiffAt,?_⟩
  let L := fderiv ℝ f (t,s)
  have e : HasFDerivAt f L (t,s) := (hf.differentiable (by simp) _).hasFDerivAt
  have e₁ : L (1,0) = c • v :=
    (e.comp_hasDerivAt_of_eq t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t s)) rfl).unique a
  have e₂ : L (0,1) = d • (-Complex.I * v) :=
    (e.comp_hasDerivAt_of_eq s ((hasDerivAt_const s t).prodMk (hasDerivAt_id' s)) rfl).unique b
  change Function.Injective L.toLinearMap
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨x,y⟩ h
  change L (x,y) = 0 at h
  have w : ((x*c : ℝ) : ℂ) - ((y*d : ℝ) : ℂ) * Complex.I = 0 := by
    apply (mul_eq_zero.mp (show (_ - _ : ℂ) * v = 0 from ?_)).resolve_right hv
    rw [show (x,y) = x • (1,0) + y • (0,1) by simp [Prod.smul_mk,Prod.mk_add_mk],
      map_add,map_smul,map_smul,e₁,e₂] at h
    simp only [Complex.real_smul] at h
    push_cast
    linear_combination h
  have u := congrArg Complex.re w
  have v' := congrArg Complex.im w
  simp [hc,hd] at u v'
  exact Prod.ext u v'

end Tube

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
