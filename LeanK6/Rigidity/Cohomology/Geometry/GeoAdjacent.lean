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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoGenerate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The two diagrams differing by one ascent share the same change of
sheet into the mixed chart. This is the geometric braid relation. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
open LeanK6.ColoredSpheres.Braid DiskBraids
variable {m : ℕ}
open Filter Atlas
namespace Sheet
variable {c d e : Sheet m} {x y z : Conf m} {u v : Points m}


def knot (a : Edge m) (i : Fin m) := if i = a.r then a.l.val else i.val

def mixed (a : Edge m) : Sheet m where
  toFun i := (knot a i : ℝ)
  monotone' := by
    intro i j h
    apply Nat.cast_le.mpr
    have ht : a.r.val = a.l.val + 1 := rfl
    unfold knot
    split_ifs <;> omega

theorem mixed_tie (a : Edge m) {i j : Fin m} (h : i < j) :
    mixed a i = mixed a j ↔ i = a.l ∧ j = a.r := by
  change (knot a i : ℝ) = (knot a j : ℝ) ↔ _
  rw [Nat.cast_inj]
  have ht : a.r.val = a.l.val+1 := rfl
  unfold knot
  split_ifs <;> omega

theorem chart_before (g : Perm m) (a : Edge m) (h : g a.l < g a.r) :
    permute g (diagram g) ∈ area (mixed a) := by
  apply of_order
  · intro i j hij
    exact horizontal_iff.mp (across g) (lt_of_not_ge fun he => hij.not_ge ((mixed a).monotone he))
  · intro i j hij he
    obtain ⟨rfl,rfl⟩ := (mixed_tie a hij).mp he
    exact Nat.cast_lt.mpr h

theorem chart_after (g : Perm m) (a : Edge m) (h : g a.l < g a.r) :
    permute g (diagram (g*a.s)) ∈ area (mixed a) := by
  apply of_order
  · intro i j hij
    change (((g*a.s).symm (g i)).val : ℝ) < ((g*a.s).symm (g j)).val
    rw [change_inv,change_inv,Equiv.symm_apply_apply,Equiv.symm_apply_apply,Nat.cast_lt]
    have hl := lt_of_not_ge fun he => hij.not_ge ((mixed a).monotone (a:=j) (b:=i) he)
    exact a.ordered hl (fun h => hij.ne ((mixed_tie a hl).mpr h))
  · intro i j hij he
    obtain ⟨rfl,rfl⟩ := (mixed_tie a hij).mp he
    exact Nat.cast_lt.mpr h

theorem coherent (m : ℕ) : Coherent (motion (m:=m)) where
  one := motion_one m
  step g a h := by
    have he := shift (up g) (up (g*a.s)) g (chart_before g a h) (chart_after g a h)
    rw [resolve (up g) g (chart_before g a h),resolve (up (g*a.s)) g (chart_after g a h),
      rank_permute,rank_permute,sorted (across g),sorted (across (g*a.s)),inv_mul_cancel,
      inv_mul_cancel_left,motion_one,inv_one,mul_one] at he
    exact (eq_mul_inv_iff_mul_eq.mp he).symm

end Sheet
end LeanK6.PeriodMaps.Sphere.Geo
