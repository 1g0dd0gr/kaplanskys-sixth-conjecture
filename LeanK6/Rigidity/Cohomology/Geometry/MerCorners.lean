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

public import LeanK6.Rigidity.Cohomology.Geometry.MerArrangement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Four sectors for reading monodromy. Both sectors on the far side
use the *same* block-reversal permutation. -/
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


abbrev Band := {z : ℂ // -1 ≤ z.re ∧ z.re ≤ 1 ∧ z ≠ 0}

def entry (m l t : ℕ) (z : Band) : Conf m :=
  ⟨arc m l t z.val,arc_conf z.property.1 z.property.2.1 z.property.2.2⟩

theorem entry_cont (m l t : ℕ) : Continuous (entry m l t) :=
  ((arc_cont _ _ _).comp continuous_subtype_val).subtype_mk _

theorem right (z : Band) (h : 0 < z.val.re) :
    entry m l t z ∈ area (horizontal m) := by
  apply horizontal_iff.mpr
  intro i j hij
  rcases ((tier m l t).monotone hij.le).eq_or_lt with he|he
  · obtain ⟨hi,hj⟩ := (tier_strict hij).mp he
    change (arc m l t z.val i).re < (arc m l t z.val j).re
    rw [arc_inner hi,arc_inner hj]
    simpa using mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij : (i.val:ℝ)<j.val) h
  · exact separated z.property.1 z.property.2.1 he

theorem top (z : Band) (h : 0 < z.val.im) :
    entry m l t z ∈ area (tier m l t) := by
  apply of_order (fun _ _ he => separated z.property.1 z.property.2.1 he)
  intro i j hij he
  obtain ⟨hi,hj⟩ := (tier_strict hij).mp he
  change (arc m l t z.val i).im < (arc m l t z.val j).im
  rw [arc_inner hi,arc_inner hj]
  simpa using mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij : (i.val:ℝ)<j.val) h

variable (bound : l+t ≤ m)

theorem left (h₀ : l+t ≤ m) (z : Band) (h : z.val.re < 0) :
    permute (mirror h₀) (entry m l t z) ∈ area (horizontal m) := by
  apply horizontal_iff.mpr
  intro i j hij
  rcases ((tier m l t).monotone hij.le).eq_or_lt with he|he
  · have hm := (mirror_lt h₀ hij).mpr ((tier_strict hij).mp he)
    obtain ⟨hi,hj⟩ := (tier_strict hij).mp he
    change (arc m l t z.val (mirror h₀ i)).re < (arc m l t z.val (mirror h₀ j)).re
    rw [arc_inner ((mirror_inside h₀ i).mpr hi),arc_inner ((mirror_inside h₀ j).mpr hj)]
    simpa using mul_lt_mul_of_neg_right (Nat.cast_lt.mpr hm :
      ((mirror h₀ j).val:ℝ)<(mirror h₀ i).val) h
  · have ht : tier m l t (mirror h₀ i) < tier m l t (mirror h₀ j) := by
      rwa [tier_mirror,tier_mirror]
    exact separated z.property.1 z.property.2.1 ht

theorem bottom (h₀ : l+t ≤ m) (z : Band) (h : z.val.im < 0) :
    permute (mirror h₀) (entry m l t z) ∈ area (tier m l t) := by
  refine of_order ?_ ?_
  · intro i j he
    have ht : tier m l t (mirror h₀ i) < tier m l t (mirror h₀ j) := by
      rwa [tier_mirror,tier_mirror]
    exact separated z.property.1 z.property.2.1 ht
  intro i j hij he
  have hm := (mirror_lt h₀ hij).mpr ((tier_strict hij).mp he)
  obtain ⟨hi,hj⟩ := (tier_strict hij).mp he
  change (arc m l t z.val (mirror h₀ i)).im < (arc m l t z.val (mirror h₀ j)).im
  rw [arc_inner ((mirror_inside h₀ i).mpr hi),arc_inner ((mirror_inside h₀ j).mpr hj)]
  simpa using mul_lt_mul_of_neg_right (Nat.cast_lt.mpr hm :
    ((mirror h₀ j).val:ℝ)<(mirror h₀ i).val) h

theorem left_rank (h₀ : l+t ≤ m) (z : Band) (h : z.val.re < 0) :
    rank (entry m l t z) = mirror h₀ :=
  Sheet.sorted (left h₀ z h)

theorem right_rank (z : Band) (h : 0 < z.val.re) :
    rank (entry m l t z) = 1 :=
  Sheet.sorted (g:=1) (right z h)

end PointCollisions
end LeanK6.PeriodMaps.Sphere.Geo
