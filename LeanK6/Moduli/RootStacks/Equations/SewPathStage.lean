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

public import LeanK6.Moduli.RootStacks.Equations.SewPath

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 65000
set_option maxRecDepth 4800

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


def carry {A B : Orbifold.Atlas} (F : A.Map B) {a b : A.Obj} (p : A.vertex a ⟶ A.vertex b) :
    B.vertex (F.base.obj a) ⟶ B.vertex (F.base.obj b) :=
  F.induced.map p

section
variable {A B : Orbifold.Atlas} (F : A.Map B) {a b c : A.Obj}

theorem carry_comp (p : A.vertex a ⟶ A.vertex b) (q : A.vertex b ⟶ A.vertex c) :
    carry F (p ≫ q) = carry F p ≫ carry F q :=
  F.induced.map_comp p q

theorem carry_jump (f : a ⟶ b) : carry F (A.jump f) = B.jump (F.base.map f) :=
  F.map_jump f

theorem carry_arc (p : Path a b) :
    carry F (A.segment ⟦p⟧) = B.segment ⟦p.map F.objects⟧ :=
  F.map_segment ⟦p⟧

end

def both {A D B : Orbifold.Atlas} (F : Atlas.Family A D B)
    {a b : A.Obj} {d e : D.Obj} (p : A.vertex a ⟶ A.vertex b) (q : D.vertex d ⟶ D.vertex e) :
    B.vertex (F.base.obj (a,d)) ⟶ B.vertex (F.base.obj (b,e)) :=
  carry (F.left d) p ≫ carry (F.right b) q

def carryH (b : Room s r) (x y : Room t r) (p : point x.base ⟶ point y.base) :
    point (room J x b).base ⟶ point (room J y b).base :=
  carry ((family J r).left b.base) (a:=x.base) (b:=y.base) p

def carryV (b : Room t r) (x y : Room s r) (p : point x.base ⟶ point y.base) :
    point (room J b x).base ⟶ point (room J b y).base :=
  carry ((family J r).right b.base) (a:=x.base) (b:=y.base) p

def carryPair (x x' : Room t r) (y y' : Room s r)
    (p : point x.base ⟶ point x'.base) (q : point y.base ⟶ point y'.base) :
    point (room J x y).base ⟶ point (room J x' y').base :=
  carryH J y x x' p ≫ carryV J x' y y' q

end Sew

end LeanK6.Divisibility.RootAlgebra
end
