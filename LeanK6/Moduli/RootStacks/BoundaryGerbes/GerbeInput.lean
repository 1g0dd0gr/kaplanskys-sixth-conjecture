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

public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeCharacter
public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeEpi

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


def input (x : Pair t s r) : On t r O × On s r O :=
  ((label x.1).point,(label x.2).point)

abbrev output (x : Pair t s r) : On n r O := (Q).obj (input x)

def charge (u : input x ⟶ input y) : Twisted t r × Twisted s r :=
  ((moves x.1 y.1 u.1).val,(moves x.2 y.2 u.2).val)

theorem charge_mem (u : input x ⟶ input y) : movePair t s r (charge u) y = x :=
  Prod.ext (moves x.1 y.1 u.1).property (moves x.2 y.2 u.2).property

def travel (g : Twisted t r × Twisted s r) (e : movePair t s r g y = x) : input x ⟶ input y :=
  (moves x.1 y.1).symm ⟨g.1,congrArg Prod.fst e⟩ ×ₘ
    (moves x.2 y.2).symm ⟨g.2,congrArg Prod.snd e⟩

theorem charge_of (g : Twisted t r × Twisted s r) (e : movePair t s r g y = x) :
    charge (travel g e) = g :=
  Prod.ext (congrArg Subtype.val ((moves x.1 y.1).apply_symm_apply _))
    (congrArg Subtype.val ((moves x.2 y.2).apply_symm_apply _))

theorem charge_inj {u v : input x ⟶ input y} (e : charge u = charge v) : u = v :=
  Prod.ext ((moves _ _).injective (Subtype.ext (congrArg Prod.fst e)))
    ((moves _ _).injective (Subtype.ext (congrArg Prod.snd e)))

theorem charge_id (x : Pair t s r) : charge (𝟙 (input x)) = 1 :=
  Prod.ext (label x.1).encode_id (label x.2).encode_id

omit [Fact (2 ≤ n)] in
theorem action_charge (x : Pair t s r) (z : Four.Root r) :
    charge (action J (input x).1 (input x).2 (angle r z)) = (rotations J r).relation z := by
  refine Prod.ext (moves_rotation x.1 (some ⟨a,J.mark⟩) z) ?_
  have e := moves_rotation x.2 none z⁻¹
  rw [map_inv] at e
  exact e


theorem Reading.along_comp {b c d : Reading m r} (u : b.point ⟶ c.point) (v : c.point ⟶ d.point) :
    b.along d (u ≫ v) = b.along c u ≫ c.along d v := by
  change inv b.realize ≫ arrowRead (m:=m) (r:=r) _ _ (u ≫ v) ≫ d.realize = _
  rw [arrowRead_comp]
  change _ = (inv b.realize ≫ arrowRead (m:=m) (r:=r) _ _ u ≫ c.realize) ≫
    inv c.realize ≫ arrowRead (m:=m) (r:=r) _ _ v ≫ d.realize
  simp only [Category.assoc,IsIso.hom_inv_id_assoc]

theorem Reading.encode_comp {b c d : Reading m r} (u : b.point ⟶ c.point) (v : c.point ⟶ d.point) :
    (b.encode d (u ≫ v)).val = (b.encode c u).val * (c.encode d v).val := by
  change (Room.code _ _ (b.along d (u ≫ v))).val = _
  rw [along_comp (c:=c),Room.code_mul]
  rfl

theorem charge_comp {z : Pair t s r} (u : input x ⟶ input y) (v : input y ⟶ input z) :
    charge (u ≫ v) = charge u * charge v :=
  Prod.ext (Reading.encode_comp (b:=label x.1) (c:=label y.1) (d:=label z.1) u.1 v.1)
    (Reading.encode_comp (b:=label x.2) (c:=label y.2) (d:=label z.2) u.2 v.2)

end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
