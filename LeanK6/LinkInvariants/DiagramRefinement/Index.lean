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

public import LeanK6.LinkInvariants.DiagramRefinement.Paste

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Refinement
open LinkPosition Slabs Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

open LinkApprox Framing Spatial LeanK6.Statements.Links
variable {C E : Type*} {n m : ℕ} [NeZero n] [NeZero m]
    {k : Fin n} {j : Fin m} {r : ℝ}

abbrev joint (k : Fin n) (j : Fin m) := finProdFinEquiv (k,j)

def coarse (q : Fin (n*m)) := (finProdFinEquiv.symm q).1

def part (q : Fin (n*m)) := (finProdFinEquiv.symm q).2

omit [NeZero n] [NeZero m] in
@[simp] theorem coarse_joint (k : Fin n) (j : Fin m) :
    coarse (joint k j) = k := by simp [coarse,joint]

omit [NeZero n] [NeZero m] in
@[simp] theorem part_joint (k : Fin n) (j : Fin m) :
    part (joint k j) = j := by simp [part,joint]

omit [NeZero n] [NeZero m] in
@[simp] theorem joint_val (k : Fin n) (j : Fin m) :
    (joint k j).val = j.val + m * k.val := rfl

omit [NeZero n] [NeZero m] in
theorem joint_all (P : Fin (n*m) → Prop) (h : ∀ k : Fin n, ∀ j : Fin m, P (joint k j)) :
    ∀ q, P q := by
  intro q
  obtain ⟨⟨k,j⟩,rfl⟩ := finProdFinEquiv.surjective q
  exact h k j

def finalIndex (m : ℕ) [NeZero m] : Fin m := ⟨m-1,by have := NeZero.pos m; omega⟩

theorem end_index : j = finalIndex m ↔ j.val + 1 = m := by
  rw [Fin.ext_iff]
  simp only [finalIndex]
  omega

theorem successor_val (k : Fin n) : (k+1).val = (k.val + 1) % n := by
  rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod]

theorem successor_wrap (a : k.val + 1 = n) : k + 1 = 0 := by
  apply Fin.ext
  rw [successor_val,a,Nat.mod_self,Fin.val_zero]

theorem joint_next (k : Fin n) (h : j ≠ finalIndex m) :
    joint k j + 1 = joint k (j + 1) := by
  have q : j.val+1 < m := by rw [Ne, end_index] at h; omega
  have t : (joint k j).val + 1 < n*m := by
    rw [joint_val,mul_comm n]
    have u := Nat.mul_le_mul_left m k.isLt
    rw [Nat.mul_succ] at u
    omega
  exact Fin.ext (by rw [Fin.val_add_one_of_lt' t,joint_val,joint_val,Fin.val_add_one_of_lt' q]; omega)

theorem joint_wrap (k : Fin n) :
    joint k (finalIndex m) + 1 = joint (k+1) (0 : Fin m) := by
  have h : (joint k (finalIndex m)).val + 1 = m * (k.val + 1) := by
    rw [joint_val,Nat.mul_succ]
    have := (end_index (j:=finalIndex m)).mp rfl
    omega
  apply Fin.ext
  rw [successor_val,h,joint_val,Fin.val_zero,zero_add,successor_val,mul_comm n,Nat.mul_mod_mul_left]

theorem joint_pred (k : Fin n) :
    joint k (0 : Fin m) - 1 = joint (k-1) (finalIndex m) := by
  rw [sub_eq_iff_eq_add,joint_wrap,sub_add_cancel]

theorem joint_previous (k : Fin n) (h : j ≠ 0) :
    joint k j - 1 = joint k (j-1) := by
  have g : j - 1 ≠ finalIndex m := by
    rw [Ne,end_index,Fin.val_sub_one_of_ne_zero h]
    have : j.val ≠ 0 := by simpa using h
    omega
  rw [sub_eq_iff_eq_add,joint_next _ g,sub_add_cancel]

def ratio (j : Fin m) (r : ℝ) := (j.val + r) / m

theorem ratio_mem (j : Fin m) (h : r ∈ Icc (0 : ℝ) 1) :
    ratio j r ∈ Icc (0 : ℝ) 1 := by
  have p : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have q : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
  exact ⟨div_nonneg (add_nonneg (by positivity) h.1) p.le,(div_le_one p).mpr (by linarith [h.2])⟩

theorem ratio_strict (j : Fin m) (h : r ∈ Ico (0 : ℝ) 1) :
    ratio j r ∈ Ico (0 : ℝ) 1 := by
  have p : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have q : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
  exact ⟨div_nonneg (add_nonneg (by positivity) h.1) p.le,(div_lt_one p).mpr (by linarith [h.2])⟩

theorem ratio_zero (m : ℕ) [NeZero m] : ratio (0 : Fin m) 0 = 0 := by simp [ratio]
theorem ratio_last (m : ℕ) [NeZero m] : ratio (finalIndex m) 1 = 1 := by
  have p : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have q : ((finalIndex m).val : ℝ) + 1 = m := by exact_mod_cast end_index.mp rfl
  rw [ratio,q,div_self p]

theorem ratio_next (h : j ≠ finalIndex m) : ratio (j+1) 0 = ratio j 1 := by
  have g : j.val+1 < m := by rw [Ne,end_index] at h; omega
  simp [ratio,Fin.val_add_one_of_lt' g]

theorem ratio_lt (j : Fin m) : ratio j 0 < ratio j 1 := by
  have p : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  exact (div_lt_div_iff_of_pos_right p).mpr (by linarith)

theorem joint_time (k : Fin n) (j : Fin m) (r : ℝ) :
    ((joint k j).val + r) / ((n*m : ℕ) : ℝ) = (k.val + ratio j r) / n := by
  have p : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have q : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [joint_val,ratio,Nat.cast_add,Nat.cast_mul]
  field_simp
  ring

end LeanK6.Divisibility.Refinement
end

