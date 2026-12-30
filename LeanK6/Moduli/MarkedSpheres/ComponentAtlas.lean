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

public import LeanK6.Moduli.MarkedSpheres.Equivalence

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

def clutchPoint (x : Pair t s r) : Marked J r :=
  ⟨(J.glue x.1 x.2).proj,by rw [clutch_forget]; exact has_seam J hs _ _⟩

theorem clutch_eq : clutchPoint J hs (r:=r) = attachPair J hs :=
  funext fun x => Subtype.ext (attach_proj J hs x).symm

def realize : Cover.Map (normalized J ht hs r) (component J r) where
  hom := (turns n r).comp (jointIncl J r)
  map := clutchPoint J hs
  equiv := by
    intro u x
    change clutchPoint J hs (jointAction J ht hs r u x) =
      turns n r (jointIncl J r u) • clutchPoint J hs x
    rw [clutch_eq]
    exact attach_act J ht hs _ _

theorem realize_cont : Continuous (realize J ht hs (r:=r)).map := by
  change Continuous (clutchPoint J hs (r:=r))
  rw [clutch_eq]
  exact (attach_continuous J hs).comp pair_continuous

include hn in
theorem realize_open : IsOpenMap (realize J ht hs (r:=r)).map := by
  change IsOpenMap (clutchPoint J hs (r:=r))
  rw [clutch_eq]
  exact (attach_embedding J ht hs hn).isOpenMap.comp pair_open

theorem realize_local : IsLocallyInjective (realize J ht hs (r:=r)).map := by
  change IsLocallyInjective (clutchPoint J hs (r:=r))
  rw [clutch_eq]
  intro x
  obtain ⟨U,o,a,b⟩ := pair_local (t:=t) (s:=s) (r:=r) x
  exact ⟨U,o,a,fun _ p _ q e => b p q (attach_injective J hs e)⟩

abbrev componentAtlas (r : ℕ) [NeZero r] := Action.atlas (component J r)

abbrev productAtlas (r : ℕ) [NeZero r] := Action.atlas (normalized J ht hs r)

def normalization (r : ℕ) [NeZero r] :
    Atlas.Map (productAtlas J ht hs r) (componentAtlas J r) :=
  Presentation.atlasMap (realize J ht hs) (realize_cont J ht hs)

include hn in
theorem normalization_equiv : (normalization J ht hs r).induced.IsEquivalence := by
  let _ : TopologicalSpace (component J r).group := ⊥
  let _ : DiscreteTopology (component J r).group := ⟨rfl⟩
  have ab : ∀ g h : (component J r).group, g*h = h*g :=
    fun g h => mul_comm (show Gauge n r from g) h
  refine Copies.equivalence (realize J ht hs) ab (realize_cont J ht hs)
    (realize_open J ht hs hn) (realize_local J ht hs) ?_ ?_
  · change ∀ b : Marked J r, ∃ (g : Gauge n r) (x : Pair t s r), g • clutchPoint J hs x = b
    rw [clutch_eq]
    exact saturated J hs
  change ∀ (x y : Pair t s r) (g : Gauge n r), g • clutchPoint J hs y = clutchPoint J hs x →
    ∃! u : (rotations J r).Glued, turns n r (jointIncl J r u) = g ∧ jointAction J ht hs r u y = x
  rw [clutch_eq]
  exact attach_lift J ht hs hn

def quotientEquivalence :
    (productAtlas J ht hs r).Orb ≌ (componentAtlas J r).Orb :=
  letI := normalization_equiv J ht hs hn (r:=r)
  (normalization J ht hs r).induced.asEquivalence

instance normalized_simply_connected : SimplyConnectedSpace (normalized J ht hs r).space := by
  have : SimplyConnectedSpace (Labelled t r) := labelled_simply_connected ht
  have : SimplyConnectedSpace (Labelled s r) := labelled_simply_connected hs
  exact inferInstanceAs (SimplyConnectedSpace (Labelled t r × Labelled s r))

def boundaryPresentation :
    (componentAtlas J r).Orb ≌ Point (normalized J ht hs r) :=
  (quotientEquivalence J ht hs hn).symm.trans (Action.presentationEquivalence _)

end Grafted

end LeanK6.Divisibility.Moduli
end
