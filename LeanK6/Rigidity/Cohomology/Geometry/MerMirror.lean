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

public import LeanK6.Rigidity.Cohomology.Geometry.MerSlide

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Reverse an entire consecutive block, keeping the other slots fixed. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
open LeanK6.ColoredSpheres.Braid DiskBraids
variable {m : ℕ}
namespace PointCollisions
variable {l t : ℕ}


def inside (l t : ℕ) (i : Fin m) := l ≤ i.val ∧ i.val < l+t

theorem inside_bounds {i : Fin m} (hi : inside l t i) : l ≤ i.val ∧ i.val < l+t := hi

instance (l t : ℕ) (i : Fin m) : Decidable (inside l t i) := by
  unfold inside;infer_instance

def reflIndex (h : l+t ≤ m) (i : Fin m) : Fin m :=
  ⟨if inside l t i then l+l+t-1-i.val else i.val,by
    unfold inside
    split <;> omega⟩

theorem reflIndex_involutive (h : l+t ≤ m) :
    Function.Involutive (reflIndex h) := by
  intro i
  apply Fin.ext
  simp only [reflIndex,inside]
  split_ifs <;> omega

def mirror (h : l+t ≤ m) : Perm m :=
  ⟨reflIndex h,reflIndex h,reflIndex_involutive h,reflIndex_involutive h⟩

@[simp] theorem mirror_inv (h : l+t ≤ m) : (mirror h)⁻¹ = mirror h := rfl

@[simp] theorem mirror_square (h : l+t ≤ m) : mirror h * mirror h = 1 :=
  Equiv.Perm.ext (reflIndex_involutive h)

theorem mirror_num (h : l+t ≤ m) (i : Fin m) :
    (mirror h i).val = if inside l t i then l+l+t-1-i.val else i.val := rfl

theorem mirror_inside (h : l+t ≤ m) (i : Fin m) :
    inside l t (mirror h i) ↔ inside l t i := by
  simp only [inside,mirror_num]
  split_ifs <;> omega

theorem mirror_outside (h : l+t ≤ m) {i : Fin m} (hi : ¬inside l t i) : mirror h i = i :=
  Fin.ext (ite_eq_right hi)

theorem mirror_lt (h : l+t ≤ m) {i j : Fin m} (hij : i < j) :
    mirror h j < mirror h i ↔ inside l t i ∧ inside l t j := by
  simp only [Fin.lt_def,mirror_num,inside]
  split_ifs <;> omega

theorem lift_rev (h : l+t ≤ m) {f g : Perm m} (e : f*g = mirror h)
    (hsub : inversions f ⊆ inversions (mirror h)) :
    positive (mirror h) = positive f * positive g := by
  rw [positive.extend hsub,← e,inv_mul_cancel_left]

theorem over_mirror (h : l+(t+1) ≤ m) (h₁ : l+1+t ≤ m) :
    positions m (over m l t) * mirror h₁ = mirror h := by
  apply Equiv.Perm.ext
  intro i
  apply Fin.ext
  rw [Equiv.Perm.mul_apply,over_num (by omega : l+t<m),mirror_num,mirror_num]
  unfold inside
  split_ifs <;> omega

theorem under_mirror (h : l+(t+1) ≤ m) (h₁ : l+t ≤ m) :
    positions m (under m l t) * mirror h₁ = mirror h := by
  apply Equiv.Perm.ext
  intro i
  apply Fin.ext
  rw [Equiv.Perm.mul_apply,under_num (by omega : l+t<m),mirror_num,mirror_num]
  unfold inside
  split_ifs <;> omega

theorem mirror_over (h : l+(t+1) ≤ m) (h₁ : l+t ≤ m) :
    mirror h₁ * positions m (over m l t) = mirror h := by
  have he := congrArg Inv.inv (under_mirror h h₁)
  rwa [mul_inv_rev,mirror_inv,mirror_inv,under_inv (by omega : l+t<m),inv_inv] at he

theorem over_sub (h : l+(t+1) ≤ m) :
    inversions (positions m (over m l t)) ⊆ inversions (mirror h) := by
  intro p hp
  obtain ⟨hl,hr⟩ := (mem_invset _ _).mp hp
  refine (mem_invset _ _).mpr ⟨hl,(mirror_lt h hl).mpr ?_⟩
  have ht : l+t<m := by omega
  change (positions m (over m l t))⁻¹ p.2 < (positions m (over m l t))⁻¹ p.1 at hr
  rw [← under_inv ht,Fin.lt_def,under_num ht,under_num ht] at hr
  unfold inside
  split_ifs at hr <;> omega

theorem under_sub (h : l+(t+1) ≤ m) :
    inversions (positions m (under m l t)) ⊆ inversions (mirror h) := by
  intro p hp
  obtain ⟨hl,hr⟩ := (mem_invset _ _).mp hp
  refine (mem_invset _ _).mpr ⟨hl,(mirror_lt h hl).mpr ?_⟩
  have ht : l+t<m := by omega
  rw [under_inv ht] at hr
  change (positions m (over m l t)) p.2 < (positions m (over m l t)) p.1 at hr
  rw [Fin.lt_def,over_num ht,over_num ht] at hr
  unfold inside
  split_ifs at hr <;> omega

theorem rev_sub (h : l+(t+1) ≤ m) (h₁ : l+t ≤ m) :
    inversions (mirror h₁) ⊆ inversions (mirror h) := by
  intro p hp
  obtain ⟨hl,hr⟩ := (mem_invset _ _).mp hp
  refine (mem_invset _ _).mpr ⟨hl,(mirror_lt h hl).mpr ?_⟩
  have hh := (mirror_lt h₁ hl).mp hr
  unfold inside at *
  omega

theorem half_square (h : l+t ≤ m) :
    positive (mirror h) * positive (mirror h) = twist m l t := by
  induction t generalizing l with
  | zero =>
    have he : mirror h = 1 := by
      ext i
      rw [mirror_num]
      simp [inside]
    rw [he,positive.one,mul_one,twist]
  | succ t ih =>
    have h₁ : l+t ≤ m := by omega
    have h₂ : l+1+t ≤ m := by omega
    have ht : l+t<m := by omega
    have left := lift_rev h (under_mirror h h₁) (under_sub h)
    have mid := lift_rev h (mirror_over h h₁) (rev_sub h h₁)
    have right := lift_rev h (over_mirror h h₂) (over_sub h)
    rw [positive_under ht] at left
    rw [positive_over ht] at mid right
    calc
      _ = under m l t * (positive (mirror h₁) * over m l t) * positive (mirror h₂) := by
        exact (congrArg₂ (· * ·) left right).trans (by simp only [mul_assoc])
      _ = _ := by
        rw [← mid,right,twist,← ih h₂]
        simp only [mul_assoc]

end PointCollisions
end LeanK6.PeriodMaps.Sphere.Geo
