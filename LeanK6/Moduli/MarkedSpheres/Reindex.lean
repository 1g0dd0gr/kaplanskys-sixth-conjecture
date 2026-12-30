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

public import LeanK6.Moduli.MarkedSpheres.DivisorAtlas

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
open LeanK6.PeriodMaps.Sphere.Geo
open LeanK6.PeriodMaps.Canonical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}
namespace Partitions
open Grafted
variable {n : ℕ} (e : m+1 = n) (d : Partition n) [NeZero r]

omit [NeZero r] in
theorem marking_injective (c : Disk m) : Function.Injective (markingGauge r c) := by
  intro a b w
  refine Subtype.ext (funext (fun i => funext (fun j => ?_)))
  obtain ⟨u,rfl⟩ := (positions m c).symm.surjective i
  obtain ⟨v,rfl⟩ := (positions m c).symm.surjective j
  exact congrArg (fun g : Gauge m r => g.val u v) w

theorem marking_surj (c : Disk m) : Function.Surjective (markingGauge r c) := by
  intro g
  obtain ⟨u,rfl⟩ := turns_onto g
  obtain ⟨v,rfl⟩ := conjDisk_onto (r:=r) c u
  exact ⟨_,marking_turns c v⟩

def rename (r : ℕ) [NeZero r] :
    Cover.Map (component (boundaryJoin e d) r) ((cut e d).atlasCover r) where
  hom := markingGauge r (position e d).braid
  map := markHomeo e d r
  equiv b x := Subtype.ext (marking_action (position e d).braid b x.val)

theorem rename_presentation : Presentation (rename e d r) where
  cont := (markHomeo e d r).continuous
  onto := (markHomeo e d r).surjective
  openMap := (markHomeo e d r).isOpenMap
  localInj := fun x => ⟨_,isOpen_univ,Set.mem_univ x,(markHomeo e d r).injective.injOn⟩
  hom x y g h := by
    obtain ⟨u,hu⟩ := marking_surj (position e d).braid g
    have a : (rename e d r).hom u = g := hu
    refine ⟨u,⟨a,?_⟩,fun v hv => marking_injective (position e d).braid (hv.1.trans a.symm)⟩
    apply (show Function.Injective (rename e d r).map from (markHomeo e d r).injective)
    exact ((rename e d r).equiv u y).trans ((congrArg (· • (rename e d r).map y) a).trans h)

def reindexMap (r : ℕ) [NeZero r] : Atlas.Map (componentAtlas (boundaryJoin e d) r) ((cut e d).atlas r) :=
  Presentation.atlasMap (rename e d r) (rename_presentation e d).cont

instance reindex_equivalence : (reindexMap e d r).induced.IsEquivalence :=
  (rename_presentation e d).refinement.projection_equivalence

end Partitions

end LeanK6.Divisibility.Moduli
end
