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

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

set_option autoImplicit false

/-! §4.1. First and second derivatives of a function of one real variable
at zero. The second order operators of the harmonic theory are read along
lines, so that the maximum principles only use this calculus. -/
noncomputable section
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter

section
variable {V V₁ V₂ V₃ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]

/-- The function has first derivative `b` and second derivative `c` at zero. -/
def Twice (f : ℝ → V) (b c : V) : Prop :=
  ∃ f' : ℝ → V, f' 0 = b ∧ (∀ᶠ t in 𝓝 0, HasDerivAt f (f' t) t) ∧ HasDerivAt f' c 0

theorem Twice.first {f : ℝ → V} {b c : V} (h : Twice f b c) : HasDerivAt f b 0 := by
  obtain ⟨f',h₀,h₁,-⟩ := h
  rw [← h₀]; exact h₁.self_of_nhds

theorem Twice.continuousAt {f : ℝ → V} {b c : V} (h : Twice f b c) : ContinuousAt f 0 :=
  h.first.continuousAt

theorem Twice.congr {f g : ℝ → V} {b c : V} (h : Twice f b c) (e : g =ᶠ[𝓝 0] f) : Twice g b c := by
  obtain ⟨f',h₀,h₁,h₂⟩ := h
  refine ⟨f',h₀,?_,h₂⟩
  filter_upwards [h₁,e.eventuallyEq_nhds] with t ht et
  exact ht.congr_of_eventuallyEq et

theorem Twice.const (v : V) : Twice (fun _ => v) 0 0 :=
  ⟨fun _ => 0,rfl,Eventually.of_forall fun t => hasDerivAt_const t v,hasDerivAt_const _ _⟩

theorem Twice.id : Twice (fun t : ℝ => t) 1 0 :=
  ⟨fun _ => 1,rfl,Eventually.of_forall fun t => hasDerivAt_id t,hasDerivAt_const _ _⟩

theorem Twice.add {f g : ℝ → V} {b c b' c' : V} (hf : Twice f b c) (hg : Twice g b' c') :
    Twice (fun t => f t + g t) (b+b') (c+c') := by
  obtain ⟨f',f₀,f₁,f₂⟩ := hf
  obtain ⟨g',g₀,g₁,g₂⟩ := hg
  refine ⟨fun t => f' t + g' t,by beta_reduce; rw [f₀,g₀],?_,f₂.add g₂⟩
  filter_upwards [f₁,g₁] with t h₁ h₂ using h₁.add h₂

/-- Composition with a continuous linear map. -/
theorem Twice.map (T : V₁ →L[ℝ] V₂) {f : ℝ → V₁} {b c : V₁} (hf : Twice f b c) :
    Twice (fun t => T (f t)) (T b) (T c) := by
  obtain ⟨f',f₀,f₁,f₂⟩ := hf
  refine ⟨fun t => T (f' t),by beta_reduce; rw [f₀],?_,T.hasFDerivAt.comp_hasDerivAt _ f₂⟩
  filter_upwards [f₁] with t h₁ using T.hasFDerivAt.comp_hasDerivAt _ h₁

theorem Twice.const_smul (r : ℝ) {f : ℝ → V} {b c : V} (hf : Twice f b c) :
    Twice (fun t => r • f t) (r • b) (r • c) := hf.map (r • ContinuousLinearMap.id ℝ V)

theorem Twice.neg {f : ℝ → V} {b c : V} (hf : Twice f b c) : Twice (fun t => -f t) (-b) (-c) :=
  hf.map (-ContinuousLinearMap.id ℝ V)

theorem Twice.sub {f g : ℝ → V} {b c b' c' : V} (hf : Twice f b c) (hg : Twice g b' c') :
    Twice (fun t => f t - g t) (b-b') (c-c') := by
  have h := hf.add hg.neg
  simpa only [sub_eq_add_neg] using h

theorem Twice.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → V} {b c : ι → V}
    (h : ∀ i ∈ s, Twice (f i) (b i) (c i)) :
    Twice (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, b i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Twice.const (0 : V)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The product rule for a bilinear map. -/
theorem Twice.bilin (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) {f : ℝ → V₁} {g : ℝ → V₂} {b c : V₁} {b' c' : V₂}
    (hf : Twice f b c) (hg : Twice g b' c') :
    Twice (fun t => B (f t) (g t)) (B b (g 0) + B (f 0) b')
      (B c (g 0) + (2 : ℝ) • B b b' + B (f 0) c') := by
  have f0 := hf.first
  have g0 := hg.first
  obtain ⟨f',f₀,f₁,f₂⟩ := hf
  obtain ⟨g',g₀,g₁,g₂⟩ := hg
  have key : ∀ {u : ℝ → V₁} {v : ℝ → V₂} {u' : V₁} {v' : V₂} {t : ℝ}, HasDerivAt u u' t →
      HasDerivAt v v' t → HasDerivAt (fun t => B (u t) (v t)) (B u' (v t) + B (u t) v') t := by
    intro u v u' v' t hu hv
    exact (B.hasFDerivAt.comp_hasDerivAt t hu).clm_apply hv
  refine ⟨fun t => B (f' t) (g t) + B (f t) (g' t),by beta_reduce; rw [f₀,g₀],?_,?_⟩
  · filter_upwards [f₁,g₁] with t h₁ h₂ using key h₁ h₂
  · have h := (key f₂ g0).add (key f0 g₂)
    rw [f₀,g₀] at h
    convert h using 1
    rw [two_smul]; abel

theorem Twice.mul {f g : ℝ → ℝ} {b c b' c' : ℝ} (hf : Twice f b c) (hg : Twice g b' c') :
    Twice (fun t => f t * g t) (b*g 0+f 0*b') (c*g 0+2*(b*b')+f 0*c') := by
  have h := hf.bilin (ContinuousLinearMap.mul ℝ ℝ) hg
  simpa only [ContinuousLinearMap.mul_apply',smul_eq_mul] using h

/-- The chain rule for a function of one real variable. -/
theorem Twice.comp {φ φ' : ℝ → ℝ} {φ₂ : ℝ} {f : ℝ → ℝ} {b c : ℝ} (hf : Twice f b c)
    (h₁ : ∀ᶠ y in 𝓝 (f 0), HasDerivAt φ (φ' y) y) (h₂ : HasDerivAt φ' φ₂ (f 0)) :
    Twice (fun t => φ (f t)) (φ' (f 0)*b) (φ₂*b^2+φ' (f 0)*c) := by
  have f0 := hf.first
  obtain ⟨f',f₀,f₁,f₂⟩ := hf
  refine ⟨fun t => φ' (f t) * f' t,by beta_reduce; rw [f₀],?_,?_⟩
  · filter_upwards [f₁,f0.continuousAt.eventually h₁] with t e₁ e₂ using e₂.comp t e₁
  · have h : HasDerivAt (fun t => φ' (f t) * f' t) (φ₂*b*f' 0+φ' (f 0)*c) 0 :=
      (h₂.comp 0 f0).fun_mul f₂
    rw [f₀] at h
    convert h using 1
    ring

theorem Twice.log {f : ℝ → ℝ} {b c : ℝ} (hf : Twice f b c) (h : f 0 ≠ 0) :
    Twice (fun t => Real.log (f t)) (b/f 0) (c/f 0-(b/f 0)^2) := by
  have e := hf.comp (φ := Real.log) (φ' := fun y => y⁻¹) (φ₂ := -(f 0^2)⁻¹)
    ((isOpen_ne.eventually_mem h).mono fun y hy => Real.hasDerivAt_log hy)
    (hasDerivAt_inv h)
  convert e using 1
  · rw [div_eq_inv_mul]
  · field_simp; ring

theorem Twice.sqrt {f : ℝ → ℝ} {b c : ℝ} (hf : Twice f b c) (h : 0 < f 0) :
    Twice (fun t => √(f t)) (b/(2*√(f 0))) (c/(2*√(f 0))-b^2/(4*(√(f 0))^3)) := by
  have hs : 0 < √(f 0) := Real.sqrt_pos.mpr h
  have e := hf.comp (φ := Real.sqrt) (φ' := fun y => 1/(2*√y)) (φ₂ := -(1/(4*(√(f 0))^3)))
    ((isOpen_ne.eventually_mem h.ne').mono fun y hy => Real.hasDerivAt_sqrt hy) (by
      have d := ((Real.hasDerivAt_sqrt h.ne').const_mul 2).fun_inv (by positivity)
      simp only [one_div]
      convert d using 1
      field_simp; ring)
  convert e using 1
  · ring
  · ring

/-- The second derivative test. -/
theorem Twice.localMin {f : ℝ → ℝ} {b c : ℝ} (hf : Twice f b c) (h : IsLocalMin f 0) :
    b = 0 ∧ 0 ≤ c := by
  have b0 : b = 0 := h.hasDerivAt_eq_zero hf.first
  refine ⟨b0,?_⟩
  by_contra! hc
  obtain ⟨f',f₀,f₁,f₂⟩ := hf
  rw [b0] at f₀
  -- the first derivative is negative on the right of zero
  have neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), f' t < 0 := by
    have s := hasDerivAt_iff_tendsto_slope.mp f₂
    have sub : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ := fun t ht => ne_of_gt ht
    have s' := (s.mono_left (nhdsWithin_mono 0 sub)).eventually (gt_mem_nhds hc)
    filter_upwards [s',self_mem_nhdsWithin] with t ht (pt : 0 < t)
    rw [slope_def_field,f₀,sub_zero,sub_zero] at ht
    by_contra! g
    exact absurd ht (not_lt.mpr (div_nonneg g pt.le))
  obtain ⟨δ,pδ,hδ⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp neg
  obtain ⟨δ',pδ',hδ'⟩ := Metric.eventually_nhds_iff.mp (f₁.and h)
  set u := min δ δ'/2 with hu
  have pu : 0 < u := by positivity
  have uδ : u < δ := by have := min_le_left δ δ'; linarith
  have uδ' : u < δ' := by have := min_le_right δ δ'; linarith
  have near : ∀ t ∈ Set.Icc 0 u, dist t 0 < δ' := fun t ht => by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]; linarith [ht.2]
  obtain ⟨t,ht,et⟩ := exists_hasDerivAt_eq_slope f f' pu
    (fun t ht => (hδ' (near t ht)).1.continuousAt.continuousWithinAt)
    (fun t ht => (hδ' (near t ⟨ht.1.le,ht.2.le⟩)).1)
  have m := (hδ' (near u ⟨pu.le,le_rfl⟩)).2
  have n := hδ (show t ∈ Set.Ioo 0 δ from ⟨ht.1,ht.2.trans uδ⟩)
  rw [et,sub_zero] at n
  exact absurd n (not_lt.mpr (div_nonneg (sub_nonneg.mpr m) pu.le))

theorem Twice.le_of_touch {f g : ℝ → ℝ} {b c b' c' : ℝ} (hf : Twice f b c) (hg : Twice g b' c')
    (e : f 0 = g 0) (h : ∀ᶠ t in 𝓝 0, f t ≤ g t) : b = b' ∧ c ≤ c' := by
  obtain ⟨h₁,h₂⟩ := (hg.sub hf).localMin (by
    filter_upwards [h] with t ht
    change g 0-f 0 ≤ g t-f t
    rw [e,sub_self]; exact sub_nonneg.mpr ht)
  exact ⟨(sub_eq_zero.mp h₁).symm,sub_nonneg.mp h₂⟩
end

section Lines
variable {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

open scoped ContDiff in
theorem two_finite : (2 : WithTop ℕ∞) ≠ ∞ := by norm_num

/-- The second derivative. -/
def hess (u : W → V) (x : W) : W →L[ℝ] W →L[ℝ] V := fderiv ℝ (fderiv ℝ u) x

theorem hess_symm {u : W → V} {x : W} (h : ContDiffAt ℝ 2 u x) (v w : W) :
    hess u x v w = hess u x w v :=
  (h.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])).eq v w

/-- The restriction of a function to a line. -/
theorem twice_line {u : W → V} {x : W} (h : ContDiffAt ℝ 2 u x) (v : W) :
    Twice (fun t : ℝ => u (x+t • v)) (fderiv ℝ u x v) (hess u x v v) := by
  have l : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x+t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have l₀ : (fun t : ℝ => x+t • v) 0 = x := by simp
  have near : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 2 u (x+t • v) := by
    have e : ∀ᶠ y in 𝓝 ((fun t : ℝ => x+t • v) 0), ContDiffAt ℝ 2 u y := by
      rw [l₀]; exact h.eventually two_finite
    exact (l 0).continuousAt.eventually e
  refine ⟨fun t => fderiv ℝ u (x+t • v) v,by beta_reduce; rw [zero_smul,add_zero],?_,?_⟩
  · filter_upwards [near] with t ht
    exact (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (l t)
  · have d : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have d' : HasFDerivAt (fderiv ℝ u) (hess u x) ((fun t : ℝ => x+t • v) 0) := by
      rw [l₀]; exact d.hasFDerivAt
    exact ((ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp_hasDerivAt 0
      (d'.comp_hasDerivAt 0 (l 0)) :)
end Lines

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
