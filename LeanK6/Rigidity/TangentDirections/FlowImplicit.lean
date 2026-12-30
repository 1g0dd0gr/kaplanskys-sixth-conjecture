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

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Norm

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

open scoped NNReal

variable {P U : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

theorem fixed_smooth {Q : P × U → U} {G : P → U} {K : P → ℝ}
    (smooth : ContDiff ℝ ∞ Q) (fixed : ∀ x, Q (x,G x) = G x)
    (nonneg : ∀ x, 0 ≤ K x)
    (lip : ∀ x u v, ‖Q (x,u) - Q (x,v)‖ ≤ K x * ‖u-v‖)
    (x : P) (hK : ContinuousAt K x) (h : K x < 1) : ContDiffAt ℝ ∞ G x := by
  let A : P × U → U := fun q => q.2 - Q q
  have s : ContDiffAt ℝ ∞ A (x,G x) := (contDiff_snd.sub smooth).contDiffAt
  have inv : ((fderiv ℝ A (x,G x)).comp (ContinuousLinearMap.inr ℝ P U)).IsInvertible := by
    let B := fun u => Q (x,u)
    have d : DifferentiableAt ℝ B (G x) :=
      ((smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
    have hd : HasFDerivAt (A ∘ Prod.mk x) (1 - fderiv ℝ B (G x)) (G x) :=
      (hasFDerivAt_id _).sub d.hasFDerivAt
    rw [←((s.differentiableAt (by simp)).hasFDerivAt.comp (G x)
      (hasFDerivAt_prodMk_right x (G x))).fderiv, hd.fderiv]
    have hl : LipschitzWith ⟨K x,nonneg x⟩ B := lipschitzWith_iff_norm_sub_le.mpr (lip x)
    have e : ‖fderiv ℝ B (G x)‖ < 1 := (norm_fderiv_le_of_lipschitz ℝ hl).trans_lt h
    obtain ⟨u,hu⟩ := isUnit_one_sub_of_norm_lt_one e
    exact ⟨ContinuousLinearEquiv.ofUnit u,hu⟩
  apply (s.contDiffAt_implicitFunction (by simp) inv).congr_of_eventuallyEq
  filter_upwards [s.eventually_apply_implicitFunction (by simp) inv,
    hK.eventually (gt_mem_nhds h)] with y e h'
  let v := s.implicitFunction (by simp) inv y
  have ev : v - Q (y,v) = G x - Q (x,G x) := e
  rw [fixed,sub_self,sub_eq_zero] at ev
  have hm := lip y (G y) v
  rw [fixed,←ev] at hm
  by_contra he
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr he)) h').not_ge hm

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
