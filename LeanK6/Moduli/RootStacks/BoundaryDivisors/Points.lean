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

public import LeanK6.Moduli.RootStacks.BoundaryDivisors.Intrinsic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
variable {S T U V : Site}
open Algebraic RootAlgebra Clutching
open LeanK6.PeriodMaps.Spheres
namespace Gerbe
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open SiteCover RootSpace Orbifold Moduli Moduli.Grafted
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps
local notation "O" => complexPoint
local notation "hm" => (Fact.out : 2 ≤ m)

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)] (J : Join t s n a)
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)
variable {x y : Pair t s r}
local notation "Q" => project J r O

theorem label_onto (W : On m r O) : ∃ x : Labelled m r, Nonempty ((label x).point ⟶ W) := by
  let L := Room.left (m:=m) (r:=r)
  let b := L.choose (curve (m:=m) (r:=r) W)
  let u : Reading m r := ⟨W,b,eqToHom (L.apply _).symm⟩
  let v : Room.From (label b.label).room u.room := ⟨1,one_smul _ _⟩
  exact ⟨b.label,⟨((label b.label).encode u).symm v⟩⟩

abbrev BoundaryPoint (r : ℕ) [NeZero r] := BoundaryOver J r O

def marked (x : Pair t s r) : BoundaryPoint J r :=
  ⟨output J x, boundary_image J (input x).1 (input x).2⟩

theorem marked_onto (W : BoundaryPoint J r) :
    ∃ x : Pair t s r, Nonempty (marked J x ⟶ W) := by
  obtain ⟨X,Y,⟨u⟩⟩ := point_from_branches J W.obj W.onBoundary
  obtain ⟨x,⟨p⟩⟩ := label_onto X
  obtain ⟨y,⟨q⟩⟩ := label_onto Y
  exact ⟨(x,y),⟨show output J (x,y) ⟶ W.obj from (Q).map (p ×ₘ q) ≫ u.map⟩⟩

end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
