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

public import LeanK6.Moduli.RootStacks.Equations.SewModel

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 190000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 7000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset
namespace Sew
variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G : Tree n} {J : Join t s n a}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

open CategoryTheory Orbifold
open scoped CategoryTheory.Prod
open RootSpace
open Moduli.RootCurve

variable [NeZero r]
 
open Filter Topology
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)

variable (J : Join t s n a)
variable {x x' : Room t r} {y y' : Room s r}

def modelRootIso (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :
    realize m r ⋙ fromCurves ≅ rootModel Fact.out := by
  rw [← to_square]
  exact CategoryTheory.Functor.isoWhiskerLeft (rootModel (m:=m) (r:=r) Fact.out) (RootSpace.result (m:=m) (r:=r)).counitIso

def comparisonOnLabels (r : ℕ) [NeZero r] :
    ((realize t r).prod (realize s r)) ⋙ ((family J r).induced ⋙ fromCurves) ≅
      ((realize t r).prod (realize s r)) ⋙
        ((fromCurves.prod fromCurves) ⋙ (rootClutch J r).induced) :=
  CategoryTheory.Functor.isoWhiskerRight (modelComparison J r) fromCurves ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (Point.family (labelledClutch J r)) (modelRootIso n r) ≪≫
    modelClutchIso J r ht hs hn ≪≫
    CategoryTheory.Functor.isoWhiskerRight (NatIso.prod (modelRootIso t r).symm (modelRootIso s r).symm)
      (rootClutch J r).induced

def rootComparison (r : ℕ) [NeZero r] :
    (family J r).induced ⋙ fromCurves ≅
      (fromCurves.prod fromCurves) ⋙ (rootClutch J r).induced :=
  let L := (representation t r).prod (representation s r)
  ((CategoryTheory.Functor.whiskeringLeft _ _ (rootAtlas n r).Orb).obj L.functor).preimageIso
    (comparisonOnLabels J r)

end Sew

end LeanK6.Divisibility.RootAlgebra
end
