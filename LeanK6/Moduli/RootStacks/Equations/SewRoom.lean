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

public import LeanK6.Moduli.RootStacks.Equations.SewAnchor

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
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
variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)

variable (J : Join t s n a)
variable {x x' : Room t r} {y y' : Room s r}


theorem standard_eq {T : Tree m} {p q : Stable m r} (e : p = q) {hp : p ∈ T.vicinity}
    {hq : q ∈ T.vicinity} : standard hp = standard hq := by
  subst q; rfl

omit [Fact (2 ≤ n)] in
theorem room_mem (x : Room t r) (y : Room s r) :
    (J.glue x.label y.label).proj ∈ (whole J x.base.tree y.base.tree).vicinity := by
  rw [J.glue_proj]
  exact graft_mem (grafted J _ _) (belongs_base x) (belongs_base y)

def room_iso (x : Room t r) (y : Room s r) :
    standard (room_mem J x y) ⟶ object J x.base y.base :=
  eqToHom (standard_eq (J.glue_proj _ _)) ≫ cmp J (aligned x) (aligned y)

def room (x : Room t r) (y : Room s r) : Room n r where
  base := object J x.base y.base
  label := J.glue x.label y.label
  key := whole J x.base.tree y.base.tree
  mem := room_mem J x y
  iso := room_iso J x y

theorem room_scale (x : Room t r) (y : Room s r) (k : Index n) :
    (room J x y).iso.scale k = (cmp J (aligned x) (aligned y)).scale k := by
  let e := standard_eq (J.glue_proj x.label y.label) (hp:=room_mem J x y)
    (hq:=graft_mem (grafted J _ _) (belongs_base x) (belongs_base y))
  change (eqToHom e).scale k * _ = _
  rw [eq_scale,one_mul]

def enter (a : Room.From x x') (b : Room.From y y') :
    Room.From (room J x y) (room J x' y') :=
  ⟨joinMotion J a.val b.val,(J.glue_act a.val b.val x'.label y'.label).symm.trans
    (congrArg₂ J.glue a.property b.property)⟩

theorem exchange_scale (a : Room.From x x') (b : Room.From y y') (k : Index n) :
    (Room.exchange (enter J a b)).scale k =
      scale hn (whole J x.base.tree y.base.tree) (whole J x'.base.tree y'.base.tree)
      (J.graft x.label.proj y.label.proj) (graftGauge J (turns t r a.val) (turns s r b.val)) k := by
  change scale hn (whole J x.base.tree y.base.tree) (whole J x'.base.tree y'.base.tree)
    (J.glue x.label y.label).proj (turns n r (joinMotion J a.val b.val)) k = _
  rw [J.glue_proj,graft_turns]

theorem exchange_square (a : Room.From x x') (b : Room.From y y') :
    Room.exchange (enter J a b) ≫ (room J x' y').iso =
      (room J x y).iso ≫ arrow J (Room.transfer a) (Room.transfer b) := by
  have e := cmp_natural J (aligned x) (aligned y) (aligned x') (aligned y')
    (transport (Room.transfer a)) (transport (Room.transfer b)) (Room.projects a) (Room.projects b)
    (aligned_square a) (aligned_square b)
  apply RootCurve.Arrow.ext
  intro k
  change (Room.exchange (enter J a b)).scale k * (room J x' y').iso.scale k =
    (room J x y).iso.scale k * (arrow J (Room.transfer a) (Room.transfer b)).scale k
  rw [exchange_scale,room_scale,room_scale]
  exact congrArg (fun z => z.scale k) e

theorem transfer (a : Room.From x x') (b : Room.From y y') :
    arrow J (Room.transfer a) (Room.transfer b) = Room.transfer (enter J a b) := by
  symm
  refine (congrArg (fun u => Groupoid.inv (room J x y).iso ≫ u) (exchange_square J a b)).trans ?_
  rw [Groupoid.inv_eq_inv]
  exact IsIso.inv_hom_id_assoc _ _

end Sew

end LeanK6.Divisibility.RootAlgebra
end
