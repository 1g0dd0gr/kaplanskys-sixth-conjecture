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

public import LeanK6.Moduli.RootStacks.Equations.SewPathImage
public import LeanK6.Moduli.RootStacks.Atlases.Inverse

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 107000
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

def bridgeArrow (p : Labelled t r) (q : Labelled s r) :
    point (room J (Room.home p) (Room.home q)).base ⟶ point (Room.home (J.glue p q)).base :=
  (bridge n r).connect
    (x:=room J (Room.home p) (Room.home q)) (y:=Room.home (J.glue p q)) rfl

theorem bridgeArrow_mark (p : Labelled t r) (q : Labelled s r) :
    pathEquiv (room J (Room.home p) (Room.home q)) (Room.home (J.glue p q))
      (bridgeArrow J p q) = 1 :=
  (bridge n r).relative_cross (x:=room J (Room.home p) (Room.home q))
    (y:=Room.home (J.glue p q)) (g:=1) (one_smul _ _)

theorem model_natural (p p' : Labelled t r) (q q' : Labelled s r)
    (g : Twisted t r) (h : Twisted s r) :
    carryPair J (Room.home p) (Room.home p') (Room.home q) (Room.home q')
      ((realize t r).map (modelEdge p p' g)) ((realize s r).map (modelEdge q q' h)) ≫
      bridgeArrow J p' q' = bridgeArrow J p q ≫
      (realize n r).map (modelEdge (J.glue p q) (J.glue p' q') (joinMotion J g h)) := by
  apply (pathEquiv (room J (Room.home p) (Room.home q)) (Room.home (J.glue p' q'))).injective
  rw [path_comp _ (room J (Room.home p') (Room.home q')),bridgeArrow_mark,mul_one,
    path_image J (Room.home p) (Room.home p') (Room.home q) (Room.home q')
      ((realize t r).map (modelEdge p p' g)) ((realize s r).map (modelEdge q q' h)),
    path_realize p p' g,path_realize q q' h,path_comp _ (Room.home (J.glue p q)),
    bridgeArrow_mark,one_mul,path_realize]

def modelComparison (r : ℕ) [NeZero r] :
    ((realize t r).prod (realize s r)) ⋙ (family J r).induced ≅
      Point.family (labelledClutch J r) ⋙ realize n r :=
  NatIso.ofComponents (fun x => asIso (bridgeArrow J x.1.lift x.2.lift))
    (fun {x y} u => model_natural J x.1.lift y.1.lift x.2.lift y.2.lift u.1 u.2)

end Sew

end LeanK6.Divisibility.RootAlgebra
end
