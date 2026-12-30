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

public import LeanK6.ColoredSpheres.Cabling.Marking
public import LeanK6.ColoredSpheres.Cabling.Winding

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 6200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Ordered
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo SphericalChart
open LeanK6.PeriodMaps.Puncture.Forget
open scoped Classical

variable {m n r : ℕ}

def leftTurn (m i : ℕ) : Disk m := (over m 0 i * under m 0 i)⁻¹

def rightTurn (m i : ℕ) : Disk m := (under m i (m-i-1) * over m i (m-i-1))⁻¹

variable {i j : ℕ}

theorem left_split (h : i < m) :
    leftTurn m i = twist m 0 i * (twist m 0 (i+1))⁻¹ := by
  rw [leftTurn,below_split h,mul_inv_rev,inv_inv]

theorem right_split (h : i < m) :
    rightTurn m i = twist m (i+1) (m-i-1) * (twist m i (m-i))⁻¹ := by
  rw [rightTurn,around_split,mul_inv_rev,inv_inv,show m-i-1+1 = m-i by omega]

theorem left_step (m i : ℕ) :
    leftTurn m (i+1) = (gen m i)⁻¹ * leftTurn m i * (gen m i)⁻¹ := by
  rw [leftTurn,leftTurn,under_last,over_last,Nat.zero_add]
  group

theorem right_step (h : i+1 < m) :
    rightTurn m i = (gen m i)⁻¹ * rightTurn m (i+1) * (gen m i)⁻¹ := by
  rw [rightTurn,show m-i-1 = m-(i+1)-1+1 by omega,under,over,rightTurn]
  group

theorem left_far (hi : i < m) (h : j+1 < i ∨ i < j) :
    Commute (leftTurn m i) (gen m j) := by
  rcases h with h|h
  · rw [left_split hi]
    exact (commute_twist_gen (by omega) (by omega) (by omega)).mul_left
      (commute_twist_gen (by omega) (by omega) (by omega)).inv_left
  · have h₁ : ∀ k, 0 ≤ k → k < 0+i → Commute (gen m j) (gen m k) :=
      fun _ _ _ => ((relations m).far _ _ (by omega)).symm
    exact ((commute_over h₁).mul_right (commute_under h₁)).inv_right.symm

theorem right_far (hi : i < m) (hj : j+1 < m) (h : j+1 < i ∨ i < j) :
    Commute (rightTurn m i) (gen m j) := by
  rcases h with h|h
  · have h₁ : ∀ k, i ≤ k → k < i+(m-i-1) → Commute (gen m j) (gen m k) :=
      fun _ _ _ => (relations m).far _ _ (by omega)
    exact ((commute_under h₁).mul_right (commute_over h₁)).inv_right.symm
  · rw [right_split hi]
    exact (commute_twist_gen (by omega) (by omega) (by omega)).mul_left
      (commute_twist_gen (by omega) (by omega) (by omega)).inv_left

theorem left_pair (hi : i+1 < m) :
    Commute (leftTurn m i * leftTurn m (i+1)) (gen m i) := by
  rw [left_split (by omega),left_split hi,← mul_assoc,mul_assoc _ (_⁻¹),inv_mul_cancel,mul_one]
  refine Commute.mul_left (commute_twist fun j _ _ => ((relations m).far j i (by omega)).symm).symm
    (commute_twist_gen (by omega) (by omega) (by omega)).inv_left

theorem right_pair (hi : i+1 < m) :
    Commute (rightTurn m (i+1) * rightTurn m i) (gen m i) := by
  rw [right_split hi,right_split (by omega),show m-(i+1) = m-i-1 by omega,
    ← mul_assoc,mul_assoc _ (_⁻¹),inv_mul_cancel,mul_one]
  refine Commute.mul_left (commute_twist fun j _ _ => (relations m).far i j (by omega)).symm
    (commute_twist_gen (by omega) (by omega) (by omega)).inv_left

theorem middle_pair (hi : i+1 < m) :
    rightTurn m i * gen m i * leftTurn m i =
      leftTurn m (i+1) * gen m i * rightTurn m (i+1) := by
  have t : ∀ j, i+1 ≤ j → j < i+1+(m-(i+1)-1) →
      Commute (leftTurn m i) (gen m j) := fun _ _ _ => left_far (by omega) (by omega)
  have c : Commute (leftTurn m i) (rightTurn m (i+1)) :=
    ((commute_under t).mul_right (commute_over t)).inv_right
  rw [right_step hi,left_step,mul_assoc _ (_⁻¹),inv_mul_cancel,mul_one,
    mul_assoc _ (_⁻¹),inv_mul_cancel,mul_one,mul_assoc,mul_assoc,c.eq]

end LeanK6.Divisibility.Ordered
end

