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

public import LeanK6.Rigidity.Cohomology.Geometry.MerMirror

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
A polynomial family over a small punctured disc in which a consecutive block collapses
to zero and the other points stay fixed.
-/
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
open Sheet


def height (l t : ℕ) (i : Fin m) := if inside l t i then l else i.val

def tier (m l t : ℕ) : Sheet m where
  toFun i := (height l t i : ℝ)
  monotone' := by
    intro i j hij
    apply Nat.cast_le.mpr
    unfold height inside
    split_ifs <;> omega

theorem tier_strict {i j : Fin m} (h : i < j) :
    tier m l t i = tier m l t j ↔ inside l t i ∧ inside l t j := by
  change (height l t i:ℝ) = (height l t j:ℝ) ↔ _
  rw [Nat.cast_inj]
  unfold height inside
  split_ifs <;> omega

theorem tier_mirror (h : l+t ≤ m) (i : Fin m) :
    tier m l t (mirror h i) = tier m l t i := by
  by_cases hi : inside l t i
  · change (height l t (mirror h i) : ℝ) = (height l t i:ℝ)
    rw [height,height,ite_eq_left ((mirror_inside h i).mpr hi),ite_eq_left hi]
  · rw [mirror_outside h hi]

def center (l t : ℕ) (i : Fin m) : ℂ :=
  if i.val < l then (i.val : ℂ) - 2*(m:ℂ)
  else if i.val < l+t then 0 else (i.val : ℂ) + 2*(m:ℂ)

def speed (l t : ℕ) (i : Fin m) : ℂ := if inside l t i then (i.val:ℂ) else 0

def arc (m l t : ℕ) (z : ℂ) (i : Fin m) := center l t i + speed l t i * z

theorem arc_cont (m l t : ℕ) : Continuous (arc m l t) := by
  unfold arc
  fun_prop

theorem arc_inner {i : Fin m} (hi : inside l t i) (z : ℂ) :
    arc m l t z i = (i.val : ℂ)*z := by
  rw [arc,center,speed,ite_eq_right (not_lt.mpr hi.1),ite_eq_left hi.2,ite_eq_left hi,zero_add]

theorem arc_left {i : Fin m} (hi : i.val < l) (z : ℂ) :
    arc m l t z i = (i.val:ℂ) - 2*(m:ℂ) := by
  have hn : ¬inside l t i := fun h => hi.not_ge h.1
  rw [arc,center,speed,ite_eq_left hi,ite_eq_right hn,zero_mul,add_zero]

theorem arc_right {i : Fin m} (hi : l+t ≤ i.val) (z : ℂ) :
    arc m l t z i = (i.val:ℂ) + 2*(m:ℂ) := by
  have hn : ¬inside l t i := fun h => h.2.not_ge hi
  rw [arc,center,speed,ite_eq_right (by omega : ¬i.val < l),ite_eq_right (not_lt.mpr hi),
    ite_eq_right hn,zero_mul,add_zero]

variable {z : ℂ}

theorem separated (hlo : -1 ≤ z.re) (hhi : z.re ≤ 1) {i j : Fin m}
    (hh : tier m l t i < tier m l t j) :
    (arc m l t z i).re < (arc m l t z j).re := by
  have h : i < j := lt_of_not_ge fun he => hh.not_ge ((tier m l t).monotone he)
  have hi : (i.val:ℝ) < m := Nat.cast_lt.mpr i.isLt
  have hj : (j.val:ℝ) < m := Nat.cast_lt.mpr j.isLt
  have hij : (i.val:ℝ) < j.val := Nat.cast_lt.mpr h
  have h₁ : 0 ≤ (i.val:ℝ) := Nat.cast_nonneg _
  have h₂ : 0 ≤ (j.val:ℝ) := Nat.cast_nonneg _
  by_cases ha : i.val < l
  · rw [arc_left ha z]
    by_cases hb : j.val < l
    · rw [arc_left hb z]
      simpa using h
    by_cases hc : j.val < l+t
    · rw [arc_inner (show inside l t j from ⟨le_of_not_gt hb,hc⟩) z]
      simp; nlinarith
    · rw [arc_right (le_of_not_gt hc) z]
      simp; linarith
  by_cases hb : i.val < l+t
  · have hs : inside l t i := ⟨le_of_not_gt ha,hb⟩
    have hc : l+t ≤ j.val := le_of_not_gt fun he =>
      hh.ne ((tier_strict h).mpr ⟨hs,by unfold inside;omega⟩)
    rw [arc_inner hs z,arc_right hc z]
    simp; nlinarith
  · rw [arc_right (le_of_not_gt hb) z,arc_right (by omega : l+t ≤ j.val) z]
    simpa using h

theorem arc_conf (hlo : -1 ≤ z.re) (hhi : z.re ≤ 1) (hz : z ≠ 0) :
    arc m l t z ∈ configurations m := by
  have dif {i j : Fin m} (h : i < j) : arc m l t z i ≠ arc m l t z j := by
    rcases ((tier m l t).monotone h.le).eq_or_lt with he|he
    · obtain ⟨hi,hj⟩ := (tier_strict h).mp he
      rw [arc_inner hi,arc_inner hj]
      intro e
      exact h.ne (Fin.ext (Nat.cast_injective (R:=ℂ) (mul_right_cancel₀ hz e)))
    · exact fun e => (separated hlo hhi he).ne (congrArg Complex.re e)
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact (dif h e).elim
  · exact h
  · exact (dif h e.symm).elim

end PointCollisions
end LeanK6.PeriodMaps.Sphere.Geo
