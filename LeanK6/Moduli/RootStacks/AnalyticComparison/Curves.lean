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

public import LeanK6.Moduli.RootStacks.Atlases.Weights
public import LeanK6.Moduli.RootStacks.AnalyticComparison.Action
public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleComparison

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

namespace Room
variable {x y z : Room m r}
local notation "hm" => (Fact.out : 2 ≤ m)

theorem cont_transfer {Y : Type*} [TopologicalSpace Y] (u v : C(Y,Room m r)) (g : Twisted m r)
    (h : ∀ y, g • (v y).label = (u y).label) :
    Continuous (fun y => (⟨_,_,transfer (x:=u y) (y:=v y) ⟨g,h y⟩⟩ : Arrows m r)) := by
  let a (y : Y) := transfer (x:=u y) (y:=v y) ⟨g,h y⟩
  refine arrows_continuous (cont_base.comp u.continuous) (cont_base.comp v.continuous) a (fun i => ?_)
  exact (((cont_iso i).comp u.continuous).inv₀ (fun y => (u y).iso.ne i)).mul
    ((cont_factor u v a (turns m r g) i).mul ((cont_iso i).comp v.continuous))

end Room


open RootComparison

def coordinateRelation (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :
    Correspondence (atlas m r) (Action.atlas (labelled m r)) where
  X := Room m r
  base := ⟨_,Room.cont_base⟩
  over := (Action.chartHomeo _).symm.toContinuousMap.comp ⟨_,Room.cont_label⟩
  left := Room.left
  right := homeoSections (f:=(⟨_,Room.cont_label⟩ : C(Room m r,(labelled m r).space)))
    Room.right (Action.chartHomeo (labelled m r)).symm
  code := Room.code
  code_id x := Subtype.ext (Room.code_one x)
  code_comp _ _ _ a b := Subtype.ext (Room.code_mul a b)

instance regularAtlas : RootComparison.Regular (atlas m r) where
  comp p q hp hq := by
    apply arrows_continuous ((atlas m r).source.comp hp) ((atlas m r).target.comp hq)
    exact fun i => ((cont_scale i).comp hp).mul ((cont_scale i).comp hq)
  inv p hp := by
    simp only [← Groupoid.inv_eq_inv]
    apply arrows_continuous ((atlas m r).target.comp hp) ((atlas m r).source.comp hp)
    exact fun i => ((cont_scale i).comp hp).inv₀ (fun t => (p t).ne i)

abbrev algebraicStack (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] := Etale.Bundled.dm m r

def chartBase (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :
    C(((algebraicStack m r).part ()).U.C,Moduli.RootCurve m r) :=
  ⟨fun z => Etale.curve (((algebraicStack m r).rep ()).a.obj z),
    (Etale.Bundled.realization m r).continuous⟩

theorem chartCovers (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :
    RootComparison.Covers (atlas m r) (chartBase m r) :=
  Etale.Bundled.covers m r

def algebraicComparison (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :
    ((algebraicStack m r).part ()).atlas.Orb ≌ (atlas m r).Orb :=
  Etale.Bundled.comparison m r

abbrev chartAtlas (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :=
  Etale.Bundled.Realization m r

abbrev chartCoordinates (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :=
  (coordinateRelation m r).normal (chartCovers m r)

def underlying (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] : C((chartCoordinates m r).X,Room m r) :=
  Reindex.Bundle.second (atlas m r) (chartBase m r) (coordinateRelation m r).base

open Reindex.Bundle in
theorem chart_compatible (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :
    (chartCoordinates m r).Compatible := by
  apply Correspondence.action_compatible
  · intro Y _ x y a ha
    exact Room.local_code ((underlying m r).comp x) ((underlying m r).comp y)
      (fun t => (x t).transport (y t) (a t)) ((continuous_transport x y a).mp ha)
  intro Y _ x y g e
  refine (continuous_transport x y _).mpr ?_
  refine (Room.cont_transfer ((underlying m r).comp x) ((underlying m r).comp y) g e).congr ?_
  intro t
  apply congrArg pack
  exact (((x t).transport (y t)).apply_symm_apply _).symm

def chartEquivalence (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] (Y : Type) [TopologicalSpace Y] :
    RootComparison.Family (chartAtlas m r) Y ≌ RootComparison.Family (atlas m r) Y :=
  (Reindex.comparison (chartCovers m r)).equivalence Y

def familyEquivalence (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] (Y : Type) [TopologicalSpace Y] :
    RootComparison.Family (atlas m r) Y ≌ RootComparison.Family (Action.atlas (labelled m r)) Y :=
  (coordinateRelation m r).equivalence (chartCovers m r) (chart_compatible m r) Y

theorem family_pull {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (q : C(Z,Y)) :
    RootComparison.Family.pull (atlas m r) q ⋙ (familyEquivalence m r Z).functor =
      (familyEquivalence m r Y).functor ⋙ RootComparison.Family.pull (Action.atlas (labelled m r)) q :=
  (coordinateRelation m r).pull_equivalence (chartCovers m r) (chart_compatible m r) q

theorem families_compatible (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :
    (coordinateRelation m r).Compatible :=
  (coordinateRelation m r).compatible (chartCovers m r) (chart_compatible m r)

end LeanK6.Divisibility.RootSpace
end

