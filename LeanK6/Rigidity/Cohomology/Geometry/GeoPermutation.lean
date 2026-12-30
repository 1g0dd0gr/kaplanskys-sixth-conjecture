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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoMovement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Permutation braids as based loops. First go to a diagram with
distinct ordered heights, then return by distinct ordered abscissas. -/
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


def horizontal (m : ℕ) : Sheet m :=
  ⟨fun i => (i.val : ℝ),fun _ _ h => Nat.cast_le.mpr h⟩

def vertical (m : ℕ) : Sheet m := ⟨fun _ => 0,monotone_const⟩

theorem horizontal_lt {i j : Fin m} : horizontal m i < horizontal m j ↔ i < j :=
  Nat.cast_lt

theorem horizontal_iff : x ∈ area (horizontal m) ↔ StrictMono (fun i => (x.val i).re) := by
  constructor
  · intro hx i j h
    exact re hx (horizontal_lt.mpr h)
  · intro h
    exact of_order (fun _ _ hh => h (horizontal_lt.mp hh))
      (fun _ _ hij hh => ((horizontal_lt.mpr hij).ne hh).elim)

theorem vertical_iff : x ∈ area (vertical m) ↔ StrictMono (fun i => (x.val i).im) := by
  constructor
  · intro hx i j h
    exact im hx h rfl
  · intro h
    exact of_order (fun _ _ hh => (lt_irrefl (0:ℝ) hh).elim) (fun _ _ hij _ => h hij)

theorem sorted {g : Perm m} (h : permute g x ∈ area (horizontal m)) : rank x = g :=
  rank_increasing x g (horizontal_iff.mp h)

def diagram (g : Perm m) : Conf m :=
  ⟨fun i => ⟨((g.symm i).val:ℝ),(i.val:ℝ)⟩,fun _ _ h =>
    Fin.ext (Nat.cast_injective (R:=ℝ) (congrArg Complex.im h))⟩

@[simp] theorem diagram_one (m : ℕ) : diagram (1 : Perm m) = origin m := rfl

theorem up (g : Perm m) : diagram g ∈ area (vertical m) :=
  vertical_iff.mpr fun _ _ h => Nat.cast_lt.mpr h

theorem across (g : Perm m) : permute g (diagram g) ∈ area (horizontal m) := by
  apply horizontal_iff.mpr
  intro i j h
  change ((g.symm (g i)).val : ℝ) < (g.symm (g j)).val
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,Nat.cast_lt]
  exact h

def motion (g : Perm m) : Ordinary m :=
  bridge (down (up g)) (down' g (across g))

theorem motion_read (g : Perm m) : read m (motion g) = positive g := by
  rw [motion,read_down (up g) g (across g),rank_permute,sorted (across g),inv_mul_cancel,positive.one,inv_one,mul_one]

theorem motion_track (g : Perm m) :
    (full m).track (origin m) (motion g) = g := tracked (up g) g (across g)

theorem motion_one (m : ℕ) : motion (1 : Perm m) = 1 :=
  aligned (up 1) (across 1)

theorem diagram_mem (hx : x ∈ area c) (g : Perm m)
    (hh : permute g x ∈ area (horizontal m)) : diagram g ∈ area c := by
  refine of_order ?_ (fun _ _ hij _ => Nat.cast_lt.mpr hij)
  intro i j hij
  change ((g.symm i).val : ℝ) < (g.symm j).val
  rw [Nat.cast_lt,← sorted hh]
  exact (rank_lt x i j).mpr (.inl (re hx hij))

theorem motion_eq (hx : x ∈ area c) (g : Perm m)
    (hh : permute g x ∈ area (horizontal m)) :
    bridge (down hx) (down' g hh) = motion g := by
  have hz := diagram_mem hx g hh
  rw [shift hx hz g hh (across g),motion,← bridge_mul (down hz) (down (up g))
    (down' g (across g)),aligned hz (up g),one_mul]

end Sheet
end LeanK6.PeriodMaps.Sphere.Geo
