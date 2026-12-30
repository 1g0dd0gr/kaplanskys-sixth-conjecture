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
public import LeanK6.SphereIntegrality.WeightProfiles.Level
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open scoped ContDiff RealInnerProductSpace
open Metric Set HarmonicMaps LeanK6.PeriodMaps.Harmonic Elliptic
attribute [local instance] InnerProductSpace.complexToReal
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {D : ClosedHermitianForm Γ X}
namespace Cut
open Real
open scoped Classical

def rise (x : ℝ) := Real.smoothTransition (2*x-1)

theorem range (x : ℝ) : 0 ≤ rise x ∧ rise x ≤ 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem low {x : ℝ} (h : x ≤ 1/2) : rise x = 0 := smoothTransition.zero_of_nonpos (by linarith)

theorem high {x : ℝ} (h : 1 ≤ x) : rise x = 1 := smoothTransition.one_of_one_le (by linarith)

theorem rise_smooth : ContDiff ℝ 1 rise :=
  (smoothTransition.contDiff (n := 1)).comp (by fun_prop : ContDiff ℝ 1 fun x : ℝ => 2*x-1)

theorem rise_deriv (x : ℝ) : HasStrictDerivAt rise (deriv rise x) x :=
  rise_smooth.contDiffAt.hasStrictDerivAt
    ((rise_smooth.differentiable one_ne_zero x).hasDerivAt) one_ne_zero

theorem low_deriv {x : ℝ} (k : x < 1/2) : deriv rise x = 0 := by
  have h : rise =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [gt_mem_nhds k] with y e using low e.le
  rw [h.deriv_eq,deriv_const]

theorem bounded : ∃ B > 0, ∀ x, ‖deriv rise x‖ ≤ B := by
  obtain ⟨M,h⟩ := (isCompact_Icc (a := (1/2:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (rise_smooth.continuous_deriv le_rfl).continuousOn
  refine ⟨max M 1,zero_lt_one.trans_le (le_max_right _ _),fun x => ?_⟩
  rcases lt_or_ge x (1/2) with k|k
  · rw [low_deriv k,norm_zero]; exact zero_le_one.trans (le_max_right _ _)
  rcases le_or_gt x 1 with l|l
  · exact (h x ⟨k,l⟩).trans (le_max_left _ _)
  have e : rise =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [lt_mem_nhds l] with y k using high k.le
  rw [e.deriv_eq,deriv_const,norm_zero]
  exact zero_le_one.trans (le_max_right _ _)

def B := bounded.choose

theorem Bpos : 0 < B := bounded.choose_spec.1

theorem Bbound (x : ℝ) : ‖deriv rise x‖ ≤ B := bounded.choose_spec.2 x

section
variable {E : Type} [NormedAddCommGroup E] {R t : ℝ} {z : E}

def radial (R t : ℝ) (z : E) := if z = 0 then 1 else rise (t * (log R - log ‖z‖))

theorem radial_range (R t : ℝ) (z : E) : 0 ≤ radial R t z ∧ radial R t z ≤ 1 := by
  rw [radial]
  split
  · exact ⟨zero_le_one,le_rfl⟩
  exact range _

theorem radial_low (a : 0 < R) (b : 0 < t) (l : R ≤ ‖z‖) : radial R t z = 0 := by
  rw [radial,ite_eq_right (norm_pos_iff.mp (a.trans_le l))]
  exact low ((mul_nonpos_of_nonneg_of_nonpos b.le (sub_nonpos.mpr (Real.log_le_log a l))).trans
    (by norm_num))

theorem radial_one (R : ℝ) (b : 0 < t) : ∀ᶠ z : E in 𝓝 0, radial R t z = 1 := by
  filter_upwards [ball_mem_nhds (0:E) (Real.exp_pos (log R - 1/t))] with y hy
  rw [radial]
  split
  · rfl
  next k =>
    rw [mem_ball,dist_zero_right] at hy
    have c := (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr k)).mpr hy
    apply high
    rw [mul_comm,← div_le_iff₀ b]
    linarith

variable [InnerProductSpace ℝ E]

theorem radial_deriv (R : ℝ) (b : 0 < t) (z : E) :
    ∃ d : Covec E, HasStrictFDerivAt (radial R t) d z ∧ ‖d‖ * ‖z‖ ≤ B*t := by
  by_cases e : z = 0
  · subst z
    exact ⟨0,(hasStrictFDerivAt_const 1 _).congr_of_eventuallyEq
      ((radial_one R b).mono fun _ h => h.symm),by simp [mul_nonneg Bpos.le b.le]⟩
  have s : ContDiffAt ℝ 1 Norm.norm z := contDiffAt_norm ℝ e
  have h := s.hasStrictFDerivAt (s.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have a := norm_pos_iff.mpr e
  have m := (((h.log a.ne').const_sub (log R)).const_mul t)
  refine ⟨_,((rise_deriv _).comp_hasStrictFDerivAt z m).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [eventually_ne_nhds e] with y k
    rw [Function.comp_apply,radial,ite_eq_right k]
  rw [norm_smul,norm_smul,Real.norm_of_nonneg b.le,norm_neg,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr a).le]
  have k : ‖fderiv ℝ Norm.norm z‖ ≤ 1 := h.hasFDerivAt.le_of_lipschitz lipschitzWith_one_norm
  rw [mul_assoc,mul_assoc,mul_assoc,show ‖z‖⁻¹ * (‖fderiv ℝ Norm.norm z‖ * ‖z‖) =
    ‖fderiv ℝ Norm.norm z‖ by field_simp]
  exact mul_le_mul (Bbound _) (mul_le_of_le_one_right b.le k) (by positivity) Bpos.le

end
end Cut

end Tilt
end SphereIntegrality
end
