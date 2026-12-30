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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocRoomBridge

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 71000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
open Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open RootComparison.Etale.Clutching.Framed RootComparison.Etale.Gerbe
open LeanK6.PeriodMaps.Spheres
variable {S T U V : Site}
variable {m t s n a r : ℕ} [NeZero r]
variable {ι : Type} {d : ι → ℕ} [∀ i, Fact (2 ≤ d i)] {P Q : Plan d n}

open SiteCover RootSpace Orbifold Moduli Moduli.Grafted
open Moduli.RootCurve
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
local notation "O" => complexPoint
variable [hn : Fact (2 ≤ n)]

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] (J : Join t s n a)

def pairOut {X : On t r O} {Y : On s r O} {A : RootCurve t r} {B : RootCurve s r}
    (u : (evaluateCurve t r).obj X ⟶ A) (v : (evaluateCurve s r).obj Y ⟶ B) :
    (evaluateCurve n r).obj ((project J r O).obj (X,Y)) ⟶ Sew.object J A B :=
  (geometric J r).val.hom.app (X,Y) ≫ Sew.arrow J u v

def points (x : ∀ i, Reading (d i) r) : ∀ i, On (d i) r O := fun i => (x i).point
def bases (x : ∀ i, Reading (d i) r) : ∀ i, Room (d i) r := fun i => (x i).room

def outgoing (x : ∀ i, Reading (d i) r) :
    {n : ℕ} → (P : Plan d n) → [Fact (2 ≤ n)] →
      (evaluateCurve n r).obj (P.stack (points x)) ⟶ (P.rooms (bases x)).base
  | _, .leaf i, _ => (x i).realize
  | _, @Plan.fork _ _ _t _s _n _a _ht _hs _hn J p q, _ =>
      pairOut J (X:=p.stack (points x)) (Y:=q.stack (points x)) (p.outgoing x) (q.outgoing x)

def total (P : Plan d n) (x : ∀ i, Reading (d i) r) : Reading n r :=
  ⟨P.stack (points x),P.rooms (bases x),P.outgoing x⟩

omit [Fact (2 ≤ t)] [Fact (2 ≤ s)] in
theorem total_label (P : Plan d n) (x : ∀ i, Reading (d i) r) :
    (P.total x).room.label = P.labelled fun i => (x i).room.label :=
  P.rooms_label (bases x)

theorem total_fork (p : Plan d t) (q : Plan d s) (x : ∀ i, Reading (d i) r) :
    (Plan.fork J p q).total x = sewn J (p.total x) (q.total x) := rfl

theorem support (X : ∀ i, On (d i) r O) : meet X (𝟙 O) :=
  fun i => (roots (d i) r).supported (X i)

def readAt (P : Plan d n) (X : ∀ i, On (d i) r O) :
    Clutching.frame ((roots n r).evaluate.obj (P.stack X)) ⟶
      P.tile (values X (𝟙 O) (support X)) :=
  P.interpret X (𝟙 O) (support X) ((roots n r).supported (P.stack X))

end LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
end
