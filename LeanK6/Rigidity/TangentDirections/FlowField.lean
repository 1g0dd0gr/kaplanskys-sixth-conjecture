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

public import LeanK6.Rigidity.TangentDirections.FlowLog

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Set
open scoped Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

namespace PlaneFlow

open Metric
open scoped NNReal

theorem strip_bound {E : Type} [NormedAddCommGroup E] {g : ℝ × ℂ → E}
    (c : Continuous g) (R : ℝ) {a : E} (e : ∀ q : ℝ × ℂ, R < ‖q.2‖ → g q = a) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc (0:ℝ) 1, ∀ z, ‖g (t,z)‖ ≤ K := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:ℂ) R)).exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) R) c.continuousOn
  refine ⟨⟨max M ‖a‖,(norm_nonneg _).trans (le_max_right _ _)⟩,fun t ht z => ?_⟩
  rcases lt_or_ge R ‖z‖ with hz|hz
  · rw [e _ hz]; exact le_max_right _ _
  exact (hM _ ⟨ht,by simpa [mem_closedBall] using hz⟩).trans (le_max_left _ _)

theorem space_deriv {g : ℝ × ℂ → ℂ} (h : ContDiff ℝ ∞ g) :
    Continuous (fun q : ℝ × ℂ => fderiv ℝ (fun z => g (q.1,z)) q.2) := by
  have d : Continuous (fun q => (fderiv ℝ g q).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) :=
    (h.continuous_fderiv (by simp)).clm_comp continuous_const
  exact d.congr (fun q => ((h.differentiable (by simp) q).hasFDerivAt.comp q.2
    (hasFDerivAt_prodMk_right q.1 q.2)).fderiv.symm)

def freeze (g : ℝ × ℂ → ℂ) (q : ℝ × ℂ) := g (Real.smoothTransition q.1,q.2)

theorem frozen_uniform {g : ℝ × ℂ → ℂ} (h : ContDiff ℝ ∞ g)
    (R : ℝ) (e : ∀ q : ℝ × ℂ, R < ‖q.2‖ → g q = 1) : Nonempty (Uniform (freeze g)) := by
  obtain ⟨L,hL⟩ := strip_bound h.continuous R e
  obtain ⟨K,hK⟩ := strip_bound (space_deriv h) R (a := 0) (by
    intro q hq
    have a : (fun z => g (q.1,z)) =ᶠ[𝓝 q.2] fun _ => (1:ℂ) := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hq)] with z hz
      exact e (q.1,z) hz
    exact a.fderiv_eq.trans (fderiv_const_apply (1:ℂ)))
  have m (t : ℝ) : Real.smoothTransition t ∈ Icc (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  refine ⟨⟨h.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd),K,L,
    fun t => hL _ (m t),fun t => ?_⟩⟩
  exact lipschitzWith_of_nnNorm_fderiv_le
    ((h.comp ((contDiff_const (c := Real.smoothTransition t)).prodMk contDiff_id)).differentiable
      (by simp)) (hK _ (m t))

structure Field (f : ℂ ≃ₜ ℂ) (R : ℝ) (X : ℝ × ℂ → ℂ) where
  uniform : Uniform X
  disk : Disk f R
  outside : ∀ t z, R < ‖z‖ → X (t,z) = 1
  log : ∀ t, ∃ L : ℂ → ℂ, Continuous L ∧ ∀ z, Complex.exp (L z) = X (t,z)
  first : ∀ z, X (0,z) = 1
  last : ∀ z, X (1,f z) = fderiv ℝ f z 1

theorem Disk.field {f : ℂ ≃ₜ ℂ} {R : ℝ} (h : Disk f R) :
    ∃ X, Nonempty (Field f R X) := by
  obtain ⟨L,c,hL,e⟩ := h.logarithm
  let G (q : ℝ × ℂ) := Complex.exp (q.1 • L q.2)
  have a : ContDiff ℝ ∞ G := (contDiff_fst.smul (c.comp contDiff_snd)).cexp
  have b (q) (hq : R < ‖q.2‖) : G q = 1 := by simp [G,e _ hq]
  obtain ⟨m⟩ := frozen_uniform a R b
  refine ⟨freeze G,⟨⟨m,h, fun t z hz => b (Real.smoothTransition t,z) hz,
    fun t => ⟨fun z => Real.smoothTransition t • L z,(continuous_const (y := Real.smoothTransition t)).smul c.continuous,
      fun _ => rfl⟩,?_,?_⟩⟩⟩
  · intro z; simp [freeze,G,Real.smoothTransition.zero_of_nonpos le_rfl]
  intro z; simp [freeze,G,Real.smoothTransition.one_of_one_le le_rfl,hL]

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
