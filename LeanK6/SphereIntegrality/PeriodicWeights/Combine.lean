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
public import LeanK6.SphereIntegrality.PeriodicWeights.Total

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
open scoped Classical
open Finset
namespace Bumps
variable (A : Bumps D) {p x : X}
open Real Cut
variable {t L v : ℝ}

theorem energy_bound (a : 0 < t) (c : 0 ≤ L)
    (k : ∀ j ∈ A.live x, L * ‖(A.cut j).grad x‖ ≤ v) :
    L * ‖(A.energy t).grad x‖ ≤ ((A.energy t).val x + (A.live x).card) * t * v := by
  rw [← A.energy_total,sum_mul,sum_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le (A.live x) fun j => (A.heat t j).grad x) c).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  simp only [heat,norm_smul,Real.norm_of_nonneg a.le,Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ = Real.exp (t*(A.cut j).val x) * t * (L * ‖(A.cut j).grad x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (k j hj) (by positivity)

theorem denom (a : 0 < t) (x : X) : 0 < 1 + (A.energy t).val x :=
  add_pos_of_pos_of_nonneg one_pos (A.energy_nn a _)

def envelope (a : 0 < t) : Test D where
  val x := t⁻¹ * Real.log (1+(A.energy t).val x)
  grad x := t⁻¹ • ((1+(A.energy t).val x)⁻¹ • (A.energy t).grad x)
  deriv x := by
    have h := (Deriv.const D x 1).add ((A.energy t).deriv x)
    rw [zero_add] at h
    exact (h.chain (Real.hasStrictDerivAt_log_of_pos (A.denom a x))).scale _

def combine (a : 0 < t) : Cut D where
  val x := rise ((A.envelope a).val x)
  grad x := deriv rise ((A.envelope a).val x) • (A.envelope a).grad x
  deriv x := ((A.envelope a).deriv x).chain (rise_deriv _)
  nonneg _ := (Cut.range _).1
  le _ := (Cut.range _).2

theorem combine_inv (a : 0 < t) (g : Γ) (x : X) :
    (A.combine a).val (g • x) = (A.combine a).val x := by
  simp only [combine,envelope,A.energy_move]

theorem combine_off (a : 0 < t) (e : A.live x = ∅) : (A.combine a).val x = 0 := by
  have v : (A.energy t).val x = 0 := by simp [energy,add,total,e]
  simp only [combine,envelope,v,add_zero,Real.log_one,mul_zero]
  exact low (by norm_num)

theorem combine_one (a : 0 < t) {j : A.J} (k : (A.cut j).val x = 1) : (A.combine a).val x = 1 := by
  apply high
  change 1 ≤ t⁻¹ * Real.log _
  rw [le_inv_mul_iff₀ a,mul_one,Real.le_log_iff_exp_le (A.denom a x)]
  simpa only [k,mul_one] using A.energy_le a x j

theorem combine_ge (a : 0 < t) (h : 1/2 ≤ (A.envelope a).val x)
    (k : ((A.live x).card : ℝ) ≤ t/2) : (A.energy t).val x + (A.live x).card ≤
      2*(1+(A.energy t).val x) := by
  change 1/2 ≤ t⁻¹ * Real.log _ at h
  rw [le_inv_mul_iff₀ a,Real.le_log_iff_exp_le (A.denom a x)] at h
  linarith [Real.add_one_le_exp (t*(1/2))]

theorem combine_bound (a : 0 < t) (h : ((A.live x).card : ℝ) ≤ t/2)
    (c : 0 ≤ L) (d : 0 ≤ v) (k : ∀ j ∈ A.live x, L * ‖(A.cut j).grad x‖ ≤ v) :
    L * ‖(A.combine a).grad x‖ ≤ 2*B*v := by
  have b := Bpos
  change L * ‖deriv rise _ • (A.envelope a).grad x‖ ≤ _
  rcases lt_or_ge ((A.envelope a).val x) (1/2) with e|e
  · rw [low_deriv e,zero_smul,norm_zero,mul_zero]
    positivity
  have r := A.denom a x
  have z : L * ‖(A.envelope a).grad x‖ ≤ 2*v := by
    simp only [envelope,norm_smul,Real.norm_of_nonneg (inv_pos.mpr a).le,
      Real.norm_of_nonneg (inv_pos.mpr r).le]
    rw [mul_left_comm L,inv_mul_le_iff₀ a,mul_left_comm L,inv_mul_le_iff₀ r]
    apply (A.energy_bound a c k).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (A.combine_ge a e h) a.le) d).trans
    exact le_of_eq (by ring)
  rw [norm_smul,mul_left_comm L]
  exact (mul_le_mul (Bbound _) z (by positivity) b.le).trans_eq (by ring)

theorem choose_t : ∃ t > (0:ℝ), ∀ x, ((A.live x).card : ℝ) ≤ t/2 := by
  obtain ⟨m,k⟩ := A.overlap
  exact ⟨2*((m:ℝ)+1),by positivity,fun x => by
    have l : ((A.live x).card : ℝ) ≤ m := by exact_mod_cast k x
    linarith⟩

end Bumps

end Tilt
end SphereIntegrality
end
