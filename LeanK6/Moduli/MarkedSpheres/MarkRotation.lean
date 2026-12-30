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

public import LeanK6.Moduli.MarkedSpheres.Angle

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable [NeZero r] (i : Option (Fin m)) (z : Four.Root r)

theorem phase_mark (j : Fin m) :
    phase r j j (atMark r i z) = if i = none ∨ i = some j then (angle r z)⁻¹ else 1 := by
  obtain ⟨a,rfl⟩ := root_exists z
  rw [map_zpow,map_zpow,map_zpow,angle_one]
  cases i with
  | none =>
    rw [atMark_outer,diagonal_geo,ite_eq_left ⟨Nat.zero_le _,j.isLt⟩,
      ite_eq_left (Or.inl rfl),inv_zpow]
  | some k =>
    have e : k.val ≤ j.val ∧ j.val < k.val+1 ↔ k = j := by rw [Fin.ext_iff]; omega
    rw [atMark_finite,diagonal_geo]
    simp only [e]
    by_cases h : k = j <;> simp [h]

theorem phase_pair {j k : Fin m} (h : j ≠ k) :
    phase r j k (atMark r i z) = if i = none then angle r z else 1 := by
  obtain ⟨a,rfl⟩ := root_exists z
  rw [map_zpow,map_zpow,map_zpow,angle_one]
  cases i with
  | none =>
    rw [atMark_outer,edge_geo (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt) le_rfl h,
      ite_eq_left ⟨⟨Nat.zero_le _,j.isLt⟩,Nat.zero_le _,k.isLt⟩,ite_eq_left rfl]
  | some l =>
    have e : j.val ≠ k.val := fun e => h (Fin.ext e)
    rw [atMark_finite,edge_geo (Nat.lt_succ_self _) l.isLt h,ite_eq_right (by omega)]
    simp

def Tree.markWeight (C : Tree m) : C.Weights r :=
  (fun _ => if i = none then angle r z else 1,
    fun j => if i = none ∨ i = some j then (angle r z)⁻¹ else 1)

theorem atMark_turns (C : Tree m) : turns m r (atMark r i z) = C.install r (C.markWeight i z) := by
  refine Subtype.ext (funext fun j => funext fun k => ?_)
  by_cases h : j = k
  · subst k
    rw [Tree.install_frame]
    exact phase_mark i z j
  rw [Tree.install_edge _ (C.fork h)]
  exact phase_pair i z h

theorem characters_mark (hm : 2 ≤ m) (p : Labelled m r) :
    rootCharacters hm p (markRotation hm p i z) =
      (fun j => if i = j then angle r z else 1,fun _ => 1) := by
  have a := Tree.flags_of_turns hm (reconstruct_coord p.proj).symm
    ((reconstruct p.proj).markWeight i z) (atMark_fixed hm p i z)
      (atMark_turns i z (reconstruct p.proj))
  refine a.trans (Prod.ext (funext ?_) (funext ?_))
  · rintro (_|j)
    · exact Tree.outer hm _
    rw [Tree.marked]
    cases i with
    | none => simp [Tree.markWeight]
    | some k => by_cases h : k = j <;> simp [Tree.markWeight,h]
  intro V
  rw [Tree.smoothing]
  exact div_self' _

end LeanK6.Divisibility.Moduli
end
