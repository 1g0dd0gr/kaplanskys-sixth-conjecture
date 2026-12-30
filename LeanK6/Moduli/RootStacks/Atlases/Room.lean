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

public import LeanK6.Moduli.RootStacks.Atlases.Atlas
public import LeanK6.Moduli.Stacks.GroupoidEquivalence.Comparison

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.RootSpace
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
open LeanK6.PeriodMaps.Spheres LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Moduli.RootCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5400
variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)]

structure Room (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] where
  base : RootCurve m r
  label : Labelled m r
  key : Tree m
  mem : label.proj ∈ key.vicinity
  iso : standard mem ⟶ base

namespace Room

def coords (x : Room m r) : RootCurve m r × Labelled m r × Label m × (Index m → ℂ) :=
  (x.base,x.label,x.key,x.iso.scale)

instance roomTopology : TopologicalSpace (Room m r) :=
  TopologicalSpace.induced coords inferInstance

theorem cont_base : Continuous (base (m:=m) (r:=r)) := (continuous_induced_dom (f:=coords)).fst

theorem cont_label : Continuous (label (m:=m) (r:=r)) := (continuous_induced_dom (f:=coords)).snd.fst

theorem cont_key : Continuous (fun x : Room m r => (show Label m from x.key)) :=
  (continuous_induced_dom (f:=coords)).snd.snd.fst

theorem cont_iso (i : Index m) : Continuous (fun x : Room m r => x.iso.scale i) :=
  (continuous_apply i).comp (continuous_induced_dom (f:=coords)).snd.snd.snd

theorem continuous {Y : Type*} [TopologicalSpace Y] (x : Y → Room m r)
    (a : Continuous fun u => (x u).base) (b : Continuous fun u => (x u).label)
    (c : Continuous fun u => (show Label m from (x u).key))
    (d : ∀ i, Continuous fun u => (x u).iso.scale i) : Continuous x :=
  continuous_induced_rng.mpr (a.prodMk (b.prodMk (c.prodMk (continuous_pi d))))

def enter {p : Labelled m r} {C : Tree m} (e : p.proj ∈ C.vicinity) : Room m r :=
  ⟨standard e,p,C,e,𝟙 _⟩

def home (p : Labelled m r) : Room m r := enter (p:=p) (around p.proj)

theorem enter_cont {Y : Type*} [TopologicalSpace Y] {p : Y → Labelled m r} {C : Tree m}
    (h : Continuous p) (e : ∀ u, (p u).proj ∈ C.vicinity) :
    Continuous (fun u => enter (p:=p u) (e u)) :=
  continuous _ (family_cont (family (Labelled.isCoveringMap.continuous.comp h) e)) h
    continuous_const (fun _ => continuous_const)

def right : GroupoidEquivalence.Sections (label (m:=m) (r:=r)) :=
  GroupoidEquivalence.Sections.make (fun p => by
    let C := reconstruct p.proj
    let U : Set (Labelled m r) := Bundle.TotalSpace.proj ⁻¹' C.vicinity
    have h (u : U) : u.val.proj ∈ C.vicinity := u.property
    exact ⟨U,around p.proj,C.vicinity_open.preimage Labelled.isCoveringMap.continuous,
      ⟨_,enter_cont (p:=fun u : U => u.val) continuous_subtypeVal h⟩,fun _ => rfl⟩)

end Room

end LeanK6.Divisibility.RootSpace
end

