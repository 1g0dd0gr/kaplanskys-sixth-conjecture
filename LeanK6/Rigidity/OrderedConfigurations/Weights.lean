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

public import LeanK6.Rigidity.OrderedConfigurations.Peripheral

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

def weight (m i j : ℕ) : Disk m :=
  if j < i then gen m (i-1) else if j = i then leftTurn m i else
    if j = i+1 then rightTurn m i else gen m i

variable {i j k : ℕ}

theorem weight_before (h : k < i) : weight m i k = gen m (i-1) := by
  rw [weight,ite_eq_left h]

theorem weight_after (h : i+1 < k) : weight m i k = gen m i := by
  simp [weight,show ¬ k < i by omega,show k ≠ i by omega,show k ≠ i+1 by omega]

theorem weight_left (m i : ℕ) : weight m i i = leftTurn m i := by simp [weight]
theorem weight_right (m i : ℕ) : weight m i (i+1) = rightTurn m i := by simp [weight]

theorem weight_far (h : i+1 < j) (hj : j < m) (k : ℕ) :
    weight m i k * weight m j (jump i k) = weight m j k * weight m i (jump j k) := by
  by_cases h₀ : k < i
  · rw [jump_other (i:=i) (by omega) (by omega),jump_other (i:=j) (by omega) (by omega),
      weight_before h₀,weight_before (by omega)]
    exact (relations m).far _ _ (by omega)
  by_cases h₁ : k = i
  · subst k
    rw [jump_at,jump_other (by omega) (by omega),weight_left,weight_before h,
      weight_before (by omega)]
    exact (left_far (by omega) (by omega)).eq
  by_cases h₂ : k = i+1
  · subst k
    rw [jump_next,jump_other (by omega) (by omega),weight_right,weight_before h,
      weight_before (by omega)]
    exact (right_far (by omega) (by omega) (by omega)).eq
  rw [jump_other (i:=i) h₁ h₂, weight_after (i:=i) (k:=k) (by omega)]
  by_cases h₃ : k < j
  · rw [jump_other (by omega) (by omega),weight_before h₃,weight_after (by omega)]
    exact (relations m).far _ _ (by omega)
  by_cases h₄ : k = j
  · subst k
    rw [jump_at,weight_left,weight_after (by omega)]
    exact (left_far hj (by omega)).symm.eq
  by_cases h₅ : k = j+1
  · subst k
    rw [jump_next,weight_right,weight_after h]
    exact (right_far hj (by omega) (by omega)).symm.eq
  rw [jump_other h₄ h₅,weight_after (i:=j) (by omega),weight_after (by omega)]
  exact (relations m).far _ _ h

theorem weight_three (h : i+1 < m) (hk : k ≤ m) :
    weight m i k * weight m (i+1) (jump i k) * weight m i (jump (i+1) (jump i k)) =
      weight m (i+1) k * weight m i (jump (i+1) k) *
        weight m (i+1) (jump i (jump (i+1) k)) := by
  by_cases h₀ : k < i
  · simp only [jump_other (i:=i) (x:=k) (by omega) (by omega),
      jump_other (i:=i+1) (x:=k) (by omega) (by omega),
      weight_before h₀,weight_before (i:=i+1) (k:=k) (by omega)]
    rw [show i+1-1 = i-1+1 by omega]
    exact (relations m).three _ (by omega)
  by_cases h₁ : k = i
  · subst k
    rw [jump_at,jump_at,jump_other (i:=i+1) (x:=i) (by omega) (by omega),jump_at,
      weight_left,weight_left,weight_after (by omega),weight_before (by omega),
      Nat.add_sub_cancel,mul_assoc (gen m i)]
    exact (left_pair h).eq
  by_cases h₂ : k = i+1
  · subst k
    rw [jump_next,jump_at (i+1),jump_other (i:=i+1) (by omega) (by omega),
      jump_other (by omega) (by omega),weight_right,weight_left,weight_left,
      weight_right,weight_before (by omega),weight_after (by omega),Nat.add_sub_cancel]
    exact middle_pair h
  by_cases h₃ : k = i+1+1
  · subst k
    rw [jump_other (i:=i) (by omega) (by omega),jump_next,jump_next,weight_right,weight_right,
      weight_after (by omega),weight_before (by omega),Nat.add_sub_cancel,mul_assoc (gen m i)]
    exact (right_pair h).symm.eq
  simp only [jump_other (i:=i) h₁ h₂,jump_other (i:=i+1) h₂ h₃,
    weight_after (i:=i) (k:=k) (by omega),weight_after (i:=i+1) (k:=k) (by omega)]
  exact (relations m).three _ (by omega)

end LeanK6.Divisibility.Ordered
end

