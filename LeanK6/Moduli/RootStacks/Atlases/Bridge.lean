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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.Curves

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

def bridge (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :
    GroupoidEquivalence.Bridge (atlas m r) (labelled m r) :=
  (coordinateRelation m r).bridge (families_compatible m r)

local notation "hm" => (Fact.out : 2 ≤ m)

scoped instance motion : ContinuousConstSMul (labelled m r).group (labelled m r).space :=
  inferInstanceAs (ContinuousConstSMul (Twisted m r) (Labelled m r))

scoped instance simple : SimplyConnectedSpace (labelled m r).space :=
  labelled_simply_connected hm

scoped instance localPaths : LocallyPathConnectedSpace (labelled m r).space :=
  Universal.local_paths (kahler hm)

def windows (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] : (bridge m r).Windows :=
  (bridge m r).windows (Universal.small_charts (kahler Fact.out))

def origin (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] : Labelled m r :=
  Classical.arbitrary ((labelled m r).space)

def realize (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :
    Point (labelled m r) ⥤ (atlas m r).Orb :=
  (windows m r).inverse (origin m r) Room.home

instance realize_equivalence : (realize m r).IsEquivalence :=
  (windows m r).inverse_equivalence (origin m r) Room.home (fun _ => rfl)

def representation (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :
    Point (labelled m r) ≌ (atlas m r).Orb :=
  (realize m r).asEquivalence

theorem realize_obj (p : Labelled m r) :
    (realize m r).obj (modelPoint p) = point (fromStable p.proj) := rfl

def pathEquiv (x y : Room m r) : (point x.base ⟶ point y.base) ≃ Twisted m r :=
  (windows m r).equivalence (origin m r) x y

def loopEquiv (x : Room m r) : (point x.base ⟶ point x.base) ≃* Twisted m r where
  __ := pathEquiv x x
  map_mul' := (bridge m r).relative_comp

theorem path_comp (x y z : Room m r) (f : point x.base ⟶ point y.base)
    (g : point y.base ⟶ point z.base) :
    pathEquiv x z (f ≫ g) = pathEquiv x y f * pathEquiv y z g :=
  (bridge m r).relative_comp f g

theorem path_realize (p q : Labelled m r) (g : Twisted m r) :
    pathEquiv (Room.home p) (Room.home q) ((realize m r).map (modelEdge p q g)) = g :=
  (windows m r).route_relative (origin m r) _ _ g


def algebraicRepresentation (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :
    ((algebraicStack m r).part ()).atlas.Orb ≌ Point (labelled m r) :=
  (algebraicComparison m r).trans (representation m r).symm

theorem algebraicConnected (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :
    ConnectedSpace ((algebraicStack m r).part ()).Orbit := by
  let P := (algebraicStack m r).part ()
  let E := algebraicRepresentation m r
  refine P.orbit_connected_iff.mpr
    ⟨⟨P.atlas.point (E.inverse.obj (modelPoint (origin m r)))⟩,?_⟩
  intro x y
  exact ⟨E.functor.preimage (1 : Twisted m r)⟩

end LeanK6.Divisibility.RootSpace
end
