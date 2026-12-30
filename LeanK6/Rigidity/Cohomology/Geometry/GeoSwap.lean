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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoColors

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Adjacent swaps with out-of-range generators acting trivially. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
open LeanK6.ColoredSpheres.Braid DiskBraids
variable {m : ℕ}

structure Edge (m : ℕ) where
  i : ℕ
  bound : i+1 < m

namespace Edge

variable (a b : Edge m)

def l : Fin m := ⟨a.i, Nat.lt_of_succ_lt a.bound⟩
def r : Fin m := ⟨a.i+1, a.bound⟩
theorem lt : a.l < a.r := by change a.i < a.i + 1; omega
theorem ne : a.l ≠ a.r := a.lt.ne
def s : Perm m := Equiv.swap a.l a.r

@[simp] theorem s_l : a.s a.l = a.r := Equiv.swap_apply_left ..
@[simp] theorem s_r : a.s a.r = a.l := Equiv.swap_apply_right ..
@[simp] theorem inv_s : a.s⁻¹ = a.s := Equiv.swap_inv ..
@[simp] theorem s_mul_s : a.s * a.s = 1 := Equiv.swap_mul_self ..
@[simp] theorem s_symm : a.s.symm = a.s := rfl

theorem fixed {i : Fin m} (hl : i ≠ a.l) (hr : i ≠ a.r) : a.s i = i :=
  Equiv.swap_apply_of_ne_of_ne hl hr

theorem ordered {u v : Fin m} (h : u < v) (hn : ¬(u = a.l ∧ v = a.r)) :
    a.s u < a.s v := by
  unfold s
  rw [Equiv.swap_apply_def,Equiv.swap_apply_def]
  have h₁ : a.r.val = a.l.val + 1 := rfl
  split_ifs <;> omega

theorem opposite {u v : Fin m} (h : a.s v < a.s u) :
    v < u ∨ u = a.l ∧ v = a.r := by
  rcases lt_trichotomy u v with he|he|he
  · exact Or.inr (by_contra fun hn => (a.ordered he hn).not_ge h.le)
  · subst v; exact (lt_irrefl _ h).elim
  · exact Or.inl he

theorem s_far_l (h : a.i + 1 < b.i) : a.s b.l = b.l := by
  apply a.fixed <;> simp only [l,r,ne_eq,Fin.mk.injEq] <;> omega

theorem s_far_r (h : a.i + 1 < b.i) : a.s b.r = b.r := by
  apply a.fixed <;> simp only [l,r,ne_eq,Fin.mk.injEq] <;> omega

theorem far_s_l (h : a.i + 1 < b.i) : b.s a.l = a.l := by
  apply b.fixed <;> simp only [l,r,ne_eq,Fin.mk.injEq] <;> omega

theorem far_s_r (h : a.i + 1 < b.i) : b.s a.r = a.r := by
  apply b.fixed <;> simp only [l,r,ne_eq,Fin.mk.injEq] <;> omega

theorem far (h : a.i+1 < b.i) : a.s * b.s = b.s * a.s := by
  apply Equiv.Perm.ext
  intro i
  simp only [Equiv.Perm.mul_apply]
  by_cases ha : i = a.l
  · rw [ha,a.s_l,far_s_r a b h,far_s_l a b h,s_l]
  by_cases hb : i = a.r
  · rw [hb,a.s_r,far_s_l a b h,far_s_r a b h,s_r]
  rw [a.fixed ha hb]
  by_cases hc : i = b.l
  · rw [hc,b.s_l,s_far_r a b h]
  by_cases hd : i = b.r
  · rw [hd,b.s_r,s_far_l a b h]
  rw [b.fixed hc hd,a.fixed ha hb]

theorem touch (h : a.i+1 = b.i) : a.r = b.l := Fin.ext h

theorem touch_right (h : a.i+1 = b.i) : a.s b.r = b.r := by
  apply a.fixed <;> simp only [l,r,ne_eq,Fin.mk.injEq] <;> omega

theorem touch_left (h : a.i+1 = b.i) : b.s a.l = a.l := by
  apply b.fixed <;> simp only [l,r,ne_eq,Fin.mk.injEq] <;> omega

theorem three (h : a.i+1 = b.i) : a.s * b.s * a.s = b.s * a.s * b.s := by
  have hn := a.lt.trans (a.touch b h ▸ b.lt : a.r < b.r)
  have he := a.ne
  rw [a.touch b h] at he
  unfold s
  rw [a.touch b h,Equiv.swap_mul_swap_mul_swap he hn.ne]
  rw [Equiv.swap_comm a.l b.l,Equiv.swap_comm b.l b.r,
    Equiv.swap_mul_swap_mul_swap b.ne.symm hn.ne.symm,Equiv.swap_comm]

end Edge
end LeanK6.PeriodMaps.Sphere.Geo
