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

public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeArrows

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 260000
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


abbrev pairPoint (x : Pair t s r) := (spherePoint x.1,spherePoint x.2)

def leap {p q : Labelled m r} (g : {g : Twisted m r // g • q = p}) :
    spherePoint p ⟶ spherePoint q := sphereJump g.val g.property

def step (u : input x ⟶ input y) : pairPoint x ⟶ pairPoint y :=
  leap (moves x.1 y.1 u.1) ×ₘ leap (moves x.2 y.2 u.2)

theorem step_map (u : input x ⟶ input y) :
    (gerbe J ht hs r).map (step u) = jump J ((Q).map u) := by
  rw [jump_eq]
  let a : (⟨x.1⟩ : Action.Chart (labelled t r)) ⟶ ⟨y.1⟩ := moves x.1 y.1 u.1
  let b : (⟨x.2⟩ : Action.Chart (labelled s r)) ⟶ ⟨y.2⟩ := moves x.2 y.2 u.2
  have e : (tensorRoots J ht hs r).base.map (a ×ₘ b) = normalizedArrow J x y (lineArrow J ((Q).map u)) :=
    Subtype.ext ((classify_map J u).symm.trans (normalizedArrow_apply J _).symm)
  have w := ((tensorRoots J ht hs r).map_jumps a b).trans
    (congrArg (productAtlas J ht hs r).jump e)
  exact congrArg (normalization J ht hs r).induced.map w

def leg (x y : Pair t s r) : pairPoint x ⟶ pairPoint y :=
  (sphere_paths ht x.1 y.1).symm 1 ×ₘ (sphere_paths hs x.2 y.2).symm 1

theorem leg_step (p q : Labelled m r) (g : Twisted m r) :
    (sphere_paths hm p q).symm g =
      (sphere_paths hm p (g • q)).symm 1 ≫ sphereJump (p:=g • q) (q:=q) g rfl := by
  apply (sphere_paths hm p q).injective
  rw [Equiv.apply_symm_apply]
  have e : ∀ (a : spherePoint p ⟶ spherePoint (g • q)) (b : spherePoint (g • q) ⟶ spherePoint q),
      sphere_paths hm p q (a ≫ b) = sphere_paths hm p _ a * sphere_paths hm _ q b :=
    fun a b => Action.label_comp (labelled m r) a b
  rw [e,Equiv.apply_symm_apply,one_mul]
  exact (sphere_jump hm g rfl).symm

def byMotion (g : Twisted t r × Twisted s r) (y : Pair t s r) :
    input (movePair t s r g y) ⟶ input y := travel g rfl

theorem byMotion_charge (g : Twisted t r × Twisted s r) (y : Pair t s r) :
    charge (byMotion g y) = g := charge_of g rfl

theorem loop_split (x : Pair t s r) (g : Twisted t r × Twisted s r) :
    atPair ht hs x.1 x.2 g = leg x (movePair t s r g x) ≫ step (byMotion g x) := by
  let w := movePair t s r g x
  have a : moves w.1 x.1 (byMotion g x).1 = ⟨g.1,rfl⟩ :=
    Subtype.ext (congrArg Prod.fst (byMotion_charge g x))
  have b : moves w.2 x.2 (byMotion g x).2 = ⟨g.2,rfl⟩ :=
    Subtype.ext (congrArg Prod.snd (byMotion_charge g x))
  rw [step,a,b]
  exact Prod.ext (leg_step x.1 x.1 g.1) (leg_step x.2 x.2 g.2)

omit [Fact (2 ≤ n)] in
theorem tensor_leg (x y : Pair t s r) :
    normalizedPaths J ht hs x y ((tensorRoots J ht hs r).induced.map (leg x y)) = 1 := by
  refine (Action.label_family (identify J ht hs r) continuous_id
    ((sphere_paths ht x.1 y.1).symm 1) ((sphere_paths hs x.2 y.2).symm 1)).trans ?_
  change (rotations J r).clutch (sphere_paths ht x.1 y.1 ((sphere_paths ht x.1 y.1).symm 1),
    sphere_paths hs x.2 y.2 ((sphere_paths hs x.2 y.2).symm 1)) = _
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact map_one _

theorem leg_trivial (x y : Pair t s r) :
    nodePaths J ht hs hn x y ((gerbe J ht hs r).map (leg x y)) = 1 :=
  (node_paths_apply J ht hs hn x y ((tensorRoots J ht hs r).induced.map (leg x y))).trans
    (tensor_leg J x y)

end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
