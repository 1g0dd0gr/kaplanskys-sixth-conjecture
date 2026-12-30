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

public import LeanK6.Moduli.MarkedSpheres.Marked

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
namespace Grafted
variable {t s n a : ℕ} (J : Join t s n a)
  [NeZero r] (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)

def pairProjection (t s r : ℕ) [NeZero r] : Pair t s r → Stable t r × Stable s r :=
  fun p => (p.1.proj,p.2.proj)

theorem pair_surj : Function.Surjective (pairProjection t s r) := by
  rintro ⟨x,y⟩
  obtain ⟨p,rfl⟩ := labelled_surj x
  obtain ⟨q,rfl⟩ := labelled_surj y
  exact ⟨(p,q),rfl⟩

theorem pair_continuous : Continuous (pairProjection t s r) :=
  (Labelled.isCoveringMap.continuous.comp continuous_fst).prodMk
    (Labelled.isCoveringMap.continuous.comp continuous_snd)

theorem pair_open : IsOpenMap (pairProjection t s r) :=
  Labelled.isCoveringMap.isOpenMap.prodMap Labelled.isCoveringMap.isOpenMap

theorem pair_local : IsLocallyInjective (pairProjection t s r) := by
  rintro ⟨p,q⟩
  obtain ⟨U,o,a,k⟩ := Labelled.isCoveringMap.isLocalHomeomorph.isLocallyInjective p
  obtain ⟨V,v,b,l⟩ := Labelled.isCoveringMap.isLocalHomeomorph.isLocallyInjective q
  exact ⟨_,o.prod v,⟨a,b⟩,fun _ hx _ hy e =>
    Prod.ext (k hx.1 hy.1 (congrArg Prod.fst e)) (l hx.2 hy.2 (congrArg Prod.snd e))⟩

def attachPair (x : Pair t s r) : Marked J r := attach J hs (pairProjection _ _ _ x)

theorem attach_proj (x : Pair t s r) : (attachPair J hs x).val = (J.glue x.1 x.2).proj :=
  (J.glue_proj _ _).symm

theorem attach_act (u : (rotations J r).Glued) (x : Pair t s r) :
    attachPair J hs (jointAction J ht hs r u x) =
    turns n r (jointIncl J r u) • attachPair J hs x := by
  obtain ⟨a,rfl⟩ := (rotations J r).clutch_onto u
  apply Subtype.ext
  rw [spin_val,attach_proj,attach_proj,joint_commutes,action_clutch,rotate_turns,
    joint_glue J a x]

include hn in
theorem attach_lift (x y : Pair t s r) (g : Gauge n r) (h : g • attachPair J hs y = attachPair J hs x) :
    ∃! u : (rotations J r).Glued, turns n r (jointIncl J r u) = g ∧
      jointAction J ht hs r u y = x := by
  have e := congrArg Subtype.val h
  rw [spin_val,attach_proj,attach_proj] at e
  obtain ⟨b,⟨hb,bx⟩,uniq⟩ := lift_arrow _ _ g e
  obtain ⟨c,ec,cy⟩ := lift_glue J ht hs hn y x b bx
  refine ⟨(rotations J r).clutch c,⟨?_,?_⟩,?_⟩
  · rwa [joint_commutes,ec]
  · rw [action_clutch]
    exact cy
  rintro u ⟨hu,eu⟩
  apply joint_unique J ht hs hn y
  · rw [joint_commutes,ec]
    apply uniq
    refine ⟨hu,?_⟩
    have k : J.glue (jointAction J ht hs r u y).1 (jointAction J ht hs r u y).2 =
        jointIncl J r u • J.glue y.1 y.2 := (inclusion J ht hs (r:=r)).equiv u y
    rw [← k,eu]
  rw [eu,action_clutch]
  exact cy.symm

end Grafted

end LeanK6.Divisibility.Moduli
end
