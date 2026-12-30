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

public import LeanK6.Rigidity.TangentDirections.FlowDrift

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

open Real

theorem fall_bound : ∃ N > 0, ∀ x : ℝ, |deriv smoothTransition x| ≤ N := by
  have c : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  obtain ⟨M,h⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1)
    (c.continuous_deriv (by simp)).continuousOn
  have m : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max M 1,m,fun x => ?_⟩
  by_cases e : x ∈ Icc (0:ℝ) 1
  · have u := h _ e
    rw [Real.norm_eq_abs] at u
    exact u.trans (le_max_left _ _)
  have a : ∃ b, smoothTransition =ᶠ[𝓝 x] fun _ => b := by
    rcases lt_or_ge x 0 with hx|hx
    · refine ⟨0,?_⟩
      filter_upwards [gt_mem_nhds hx] with z hz
      exact smoothTransition.zero_of_nonpos hz.le
    refine ⟨1,?_⟩
    filter_upwards [lt_mem_nhds (lt_of_not_ge (fun h => e ⟨hx,h⟩))] with z hz
    exact smoothTransition.one_of_one_le hz.le
  obtain ⟨b,d⟩ := a
  simp [d.deriv_eq]

structure Fall (M A B : ℝ) (a : ℝ → ℝ) : Prop where
  lt : A < B
  smooth : ContDiff ℝ ∞ a
  left : ∀ x, x ≤ A → a x = 1
  right : ∀ x, B ≤ x → a x = 0
  range : ∀ x, a x ∈ Icc (0:ℝ) 1
  slow : ∀ x y : ℝ, |y| ≤ M → 0 < 1 + y * deriv a x

theorem make_fall (M A : ℝ) (hM : 0 < M) :
    ∃ B a, Fall M A B a := by
  obtain ⟨N,hN,d⟩ := fall_bound
  let D := M*N+1
  have hd : 0 < D := by unfold D; positivity
  let a (x) := 1 - smoothTransition ((x-A)/D)
  have c : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  refine ⟨A+D,a,lt_add_of_pos_right _ hd,contDiff_const.sub
    (c.comp ((contDiff_id.sub contDiff_const).div_const _)),fun x hx => ?_,fun x hx => ?_,
    fun x => ?_,fun x y hy => ?_⟩
  · simp [a,smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hx) hd.le)]
  · simp [a,smoothTransition.one_of_one_le ((one_le_div hd).mpr (by linarith : D ≤ x-A))]
  · exact ⟨sub_nonneg.mpr (smoothTransition.le_one _),
      sub_le_self _ (smoothTransition.nonneg _)⟩
  have k : HasDerivAt a (-(deriv smoothTransition ((x-A)/D) * (1/D))) x :=
    (((c.differentiable (by simp) _).hasDerivAt.comp x
      (((hasDerivAt_id' x).sub_const A).div_const D))).const_sub 1
  rw [k.deriv]
  have b : |y * -(deriv smoothTransition ((x-A)/D) * (1/D))| < 1 := by
    rw [abs_mul,abs_neg,abs_mul,abs_div,abs_one,abs_of_pos hd,←mul_assoc,
      ←div_eq_mul_one_div,div_lt_one hd]
    exact (mul_le_mul hy (d _) (abs_nonneg _) hM.le).trans_lt (lt_add_one _)
  linarith [(abs_lt.mp b).1]

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
