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

public import LeanK6.Moduli.MarkedSpheres.Normalize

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
open LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold
open CategoryTheory

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}
variable {t s n a : ℕ} (J : Join t s n a)
  [NeZero r] (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)

include ht hs hn in
theorem lift_glue (p q : Pair t s r) (g : Twisted n r)
    (e : g • J.glue p.1 p.2 = J.glue q.1 q.2) :
    ∃ u : Twisted t r × Twisted s r, joint J r u = g ∧ movePair t s r u p = q := by
  have k := (labelled_orbit_iff _ _).mp ⟨g,e⟩
  rw [clutch_forget,clutch_forget] at k
  have j : (forget p.1.proj,forget p.2.proj) = (forget q.1.proj,forget q.2.proj) :=
    Grafted.clutch_injective J k
  obtain ⟨b,hb⟩ := (labelled_orbit_iff p.1 q.1).mpr (congrArg Prod.fst j)
  obtain ⟨c,hc⟩ := (labelled_orbit_iff p.2 q.2).mpr (congrArg Prod.snd j)
  let f : Twisted t r × Twisted s r := (b,c)
  have fix : ((joint J r f)⁻¹ * g) • J.glue p.1 p.2 = J.glue p.1 p.2 := by
    have d := joint_glue J f p
    dsimp only [f] at d
    rw [mul_smul,e,← hb,← hc,← d,inv_smul_smul]
  let u : Automorphisms (J.glue p.1 p.2) := ⟨_,fix⟩
  let a := branches J p.1 p.2 ht hs hn u 1
  have w : joint J r (a.1.val,a.2.val) = (joint J r f)⁻¹ * g :=
    congrArg Subtype.val (branches_glue J p.1 p.2 ht hs hn u 1)
  refine ⟨f * (a.1.val,a.2.val),by rw [map_mul,w,mul_inv_cancel_left],?_⟩
  have m : movePair t s r (a.1.val,a.2.val) p = p :=
    Prod.ext (MulAction.mem_stabilizer_iff.mp a.1.property) (MulAction.mem_stabilizer_iff.mp a.2.property)
  rw [map_mul]
  exact (congrArg (movePair t s r f) m).trans (Prod.ext hb hc)

include ht hs hn in
theorem joint_bound (p : Pair t s r) (g : Twisted t r × Twisted s r)
    (e : joint J r g = 1) (a : movePair t s r g p = p) :
    (rotations J r).clutch g = 1 := by
  let u : Automorphisms p.1 × Automorphisms p.2 :=
    (⟨g.1,congrArg Prod.fst a⟩,⟨g.2,congrArg Prod.snd a⟩)
  have h : u ∈ (glueAutomorphisms J p.1 p.2).ker := MonoidHom.mem_ker.mpr (Subtype.ext e)
  rw [anti_kernel J p.1 p.2 ht hs hn] at h
  obtain ⟨z,hz⟩ := h
  apply MonoidHom.mem_ker.mp
  rw [Node.Branches.clutch_kernel]
  exact ⟨z,congrArg (fun k => (k.1.val,k.2.val)) hz⟩


include hn in
theorem joint_unique (p : Pair t s r) {u v : (rotations J r).Glued}
    (e : jointIncl J r u = jointIncl J r v)
    (a : jointAction J ht hs r u p = jointAction J ht hs r v p) : u = v := by
  obtain ⟨b,hb⟩ := (rotations J r).clutch_onto (v⁻¹ * u)
  have h : jointAction J ht hs r (v⁻¹ * u) p = p := by
    have w := congrArg (jointAction J ht hs r v⁻¹) a
    change (jointAction J ht hs r v⁻¹ * jointAction J ht hs r u) p =
      (jointAction J ht hs r v⁻¹ * jointAction J ht hs r v) p at w
    rw [← map_mul,← map_mul,inv_mul_cancel,map_one] at w
    exact w
  symm
  apply inv_mul_eq_one.mp
  rw [← hb]
  apply joint_bound J ht hs hn p
  · rw [← joint_commutes,hb,map_mul,map_inv,e,inv_mul_cancel]
  rw [← hb,action_clutch] at h
  exact h

end LeanK6.Divisibility.Moduli
end
