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

public import LeanK6.Moduli.RootStacks.BoundaryDivisors.Comparison

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 240000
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


def glued (x : Pair t s r) : Reading n r := sewn J (label x.1) (label x.2)

def ambientArrow (x y : Pair t s r) :
    (output J x ⟶ output J y) ≃ (chartD J x ⟶ chartD J y) :=
  ((glued J x).encode (glued J y)).trans
    (Equiv.ofBijective (fun g : Room.From (glued J x).room (glued J y).room =>
      ⟨turns n r g.val,Subtype.ext (Room.projects g)⟩) (by
      constructor
      · intro u v e
        exact Subtype.ext (Moduli.lift_unique (congrArg Subtype.val e)
          (u.property.trans v.property.symm))
      · intro g
        have e : rotate g.val (glued J y).room.label.proj = (glued J x).room.label.proj :=
          congrArg Subtype.val g.property
        obtain ⟨v,⟨h,d⟩,_⟩ := Moduli.lift_arrow _ _ g.val e
        exact ⟨⟨v,d⟩,Subtype.ext h⟩))

theorem code_on_map (u : input x ⟶ input y) :
    ((glued J x).encode (glued J y) ((Q).map u)).val = joint J r (charge u) :=
  congrArg Subtype.val (sewn_commutes J (x:=label x.1) (y:=label x.2)
    (x':=label y.1) (y':=label y.2) u.1 u.2)

theorem normalized_lift (u : output J x ⟶ output J y) :
    ((glued J x).encode (glued J y) u).val = jointIncl J r (classify J u) := by
  obtain ⟨p,rfl⟩ := complex_onto J (input x) (input y) u
  rw [code_on_map,classify_map,joint_commutes]

theorem normalization_square (u : output J x ⟶ output J y) :
    (normalization J ht hs r).base.map (normalizedArrow J x y (lineArrow J u)) =
      ambientArrow J x y u :=
  Subtype.ext (congrArg (turns n r) ((congrArg (jointIncl J r) (normalizedArrow_apply J u)).trans
    (normalized_lift J u).symm))

def jump (u : output J x ⟶ output J y) : nodePoint J hs x ⟶ nodePoint J hs y :=
  (componentAtlas J r).jump (ambientArrow J x y u)

theorem jump_eq (u : output J x ⟶ output J y) :
    jump J u = (normalization J ht hs r).induced.map
      ((productAtlas J ht hs r).jump (normalizedArrow J x y (lineArrow J u))) := by
  rw [(normalization J ht hs r).map_jump,normalization_square]
  rfl

theorem jump_class (u : output J x ⟶ output J y) :
    nodePaths J ht hs hn x y (jump J u) = classify J u := by
  rw [jump_eq,node_paths_apply]
  exact (Action.label_jump (normalized J ht hs r) (normalizedArrow J x y (lineArrow J u))).trans
    (normalizedArrow_apply J u)

end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
