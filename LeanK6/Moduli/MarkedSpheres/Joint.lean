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

public import LeanK6.Moduli.MarkedSpheres.MarkRotation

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

variable {t s n a : ℕ} (J : Join t s n a)

abbrev joint (r : ℕ) := clutchHom r J.sum J.mark J.one

def rotations (r : ℕ) : Node.Branches (Four.Root r) (Twisted t r) (Twisted s r) where
  a := atMark r (some ⟨a,J.mark⟩)
  b := atMark r none
  left := atMark_center _
  right := atMark_center _

theorem joint_balance (r : ℕ) : ∀ z, joint J r ((rotations J r).a z,1) =
    joint J r (1,(rotations J r).b z) := by
    intro z
    obtain ⟨d,rfl⟩ := root_exists z
    change joint J r (atMark r (some ⟨a,J.mark⟩) _,1) =
      joint J r (1,atMark r none _)
    rw [map_zpow,map_zpow,atMark_finite,atMark_outer,clutchHom_mk,clutchHom_mk,map_one,map_one,
      mul_one,one_mul,map_zpow,map_zpow,clutch_node J.sum J.mark J.one]

def jointIncl (r : ℕ) : (rotations J r).Glued →* Twisted n r :=
  ((rotations J r).descend (joint J r) (joint_balance J r)).choose

theorem joint_commutes (u : Twisted t r × Twisted s r) :
    jointIncl J r ((rotations J r).clutch u) = joint J r u :=
  ((rotations J r).descend (joint J r) (joint_balance J r)).choose_spec.1 u

theorem joint_anti (z : Four.Root r) :
    joint J r ((rotations J r).relation z) = 1 := by
  have k : (rotations J r).relation z ∈ (rotations J r).clutch.ker := by
    rw [Node.Branches.clutch_kernel]
    exact ⟨z,rfl⟩
  rw [← joint_commutes,MonoidHom.mem_ker.mp k,map_one]

variable [NeZero r] (p : Labelled t r) (q : Labelled s r)
  (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)

def antiRotation :
    Four.Root r →* Automorphisms p × Automorphisms q :=
  ((markRotation ht p (some ⟨a,J.mark⟩)).prodMap (markRotation hs q none)).comp (Node.anti _)

theorem anti_trivial (z : Four.Root r) :
    glueAutomorphisms J p q (antiRotation J p q ht hs z) = 1 :=
  Subtype.ext (joint_anti J z)

theorem first_anti (z : Four.Root r) :
    firstRoot J p ht (antiRotation J p q ht hs z).1 = angle r z := by
  change (rootCharacters ht p (markRotation ht p (some ⟨a,J.mark⟩) z)).1
    (some ⟨a,J.mark⟩) = _
  rw [characters_mark]
  exact ite_eq_left rfl


include hn in
theorem anti_kernel :
    (glueAutomorphisms J p q).ker = (antiRotation J p q ht hs).range := by
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := (angle r).surjective (firstRoot J p ht x.1)
    refine ⟨z,(branchEquiv J p q ht hs hn).injective (Prod.ext ?_ ?_)⟩
    · exact (anti_trivial J p q ht hs z).trans (MonoidHom.mem_ker.mp hx).symm
    exact (first_anti J p q ht hs z).trans hz
  rintro ⟨z,rfl⟩
  exact MonoidHom.mem_ker.mpr (anti_trivial J p q ht hs z)

theorem anti_injective : Function.Injective (antiRotation J p q ht hs) := by
  intro u v e
  apply (angle r).injective
  rw [← first_anti J p q ht hs u,← first_anti J p q ht hs v,e]

end LeanK6.Divisibility.Moduli
end
