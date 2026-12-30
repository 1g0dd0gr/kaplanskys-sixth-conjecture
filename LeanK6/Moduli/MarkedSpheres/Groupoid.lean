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

public import LeanK6.Moduli.MarkedSpheres.Lifts
public import LeanK6.Moduli.Stacks.Orbifolds.Action

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold
open CategoryTheory

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

instance moduliTopology : TopologicalSpace (Curves m) :=
  TopologicalSpace.induced Curves.coords inferInstance

theorem embedding : Topology.IsEmbedding (Curves.coords (m:=m)) := ⟨⟨rfl⟩,Curves.injective⟩

instance hausdorff : T2Space (Curves m) := embedding.t2Space

variable [NeZero r]

theorem quotient : IsQuotientMap (forget (m:=m) (r:=r)) := by
  apply IsQuotientMap.of_surjective_continuous (forget_surjective r)
  apply continuous_induced_rng.mpr
  rw [show Curves.coords ∘ (forget (m:=m) (r:=r)) = project from funext coords_forget]
  exact project_continuous

theorem labelled_quotient :
    IsQuotientMap (fun p : Labelled m r => forget p.proj) :=
  quotient.comp (Labelled.isCoveringMap.isOpenMap.isQuotientMap
    Labelled.isCoveringMap.continuous labelled_surj)

variable (m r) in
def labelled : Cover := ⟨Twisted m r,Labelled m r⟩

instance rotation : MulAction (Gauge m r) (Stable m r) where
  smul := rotate
  one_smul := rotate_one
  mul_smul := rotate_mul

instance continuous_rotation : ContinuousConstSMul (Gauge m r) (Stable m r) :=
  ⟨fun g => Continuous.subtype_mk ((move_continuous g).comp continuous_subtypeVal) _⟩

variable (m r) in
def rooted : Cover := ⟨Gauge m r,Stable m r⟩

instance labelledTop : TopologicalSpace (labelled m r).space := inferInstanceAs (TopologicalSpace (Labelled m r))
instance rootedTop : TopologicalSpace (rooted m r).space := inferInstanceAs (TopologicalSpace (Stable m r))

def comparisonMap : Cover.Map (labelled m r) (rooted m r) where
  hom := turns m r
  map := Bundle.TotalSpace.proj
  equiv := fun t p => (rotate_turns t p).symm

variable (m r) in
def projection : Orbifold.Action.Chart (labelled m r) ⥤ Orbifold.Action.Chart (rooted m r) where
  obj p := ⟨comparisonMap.map p.val⟩
  map a := ⟨turns m r a.val,((comparisonMap.equiv a.val _).symm.trans
    (congrArg comparisonMap.map a.property))⟩
  map_id _ := Subtype.ext (map_one (turns m r))
  map_comp _ _ := Subtype.ext (map_mul (turns m r) _ _)

theorem projection_onto : Function.Surjective (projection m r).obj := by
  rintro ⟨x⟩
  obtain ⟨p,rfl⟩ := labelled_surj (m:=m) (r:=r) x
  exact ⟨⟨p⟩,rfl⟩

instance projection_equivalence : (projection m r).IsEquivalence where
  faithful := ⟨fun {p q} a b e => Subtype.ext
    (lift_unique (p:=q.val) (congrArg Subtype.val e) (a.property.trans b.property.symm))⟩
  full := ⟨fun {p q} g => by
    obtain ⟨t,ht,_⟩ := lift_arrow q.val p.val g.val g.property
    exact ⟨⟨t,ht.2⟩,Subtype.ext ht.1⟩⟩
  essSurj := ⟨fun y => by
    obtain ⟨x,rfl⟩ := projection_onto y
    exact ⟨x,⟨Iso.refl _⟩⟩⟩

variable (m r) in
def equivalence : Orbifold.Action.Chart (labelled m r) ≌ Orbifold.Action.Chart (rooted m r) :=
  (projection m r).asEquivalence

theorem projection_covering : IsCoveringMap (projection m r).obj :=
  (Labelled.isCoveringMap.comp_homeomorph (Orbifold.Action.chartHomeo (labelled m r))).homeomorph_comp
    (Orbifold.Action.chartHomeo (rooted m r)).symm

end LeanK6.Divisibility.Moduli
end
