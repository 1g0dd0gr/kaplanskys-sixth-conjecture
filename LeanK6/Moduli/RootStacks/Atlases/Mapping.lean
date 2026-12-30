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

public import LeanK6.Moduli.RootStacks.Atlases.Tracks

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

open RootForms
local notation "hm" => (Fact.out : 2 ≤ m)
local notation "Ω" => (stack r (Fact.out : 2 ≤ m))
open BoundaryRigidity
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
open Presentations GeneralForms
variable {n : ℕ} [Fact (2 ≤ n)]
local notation "hn" => (Fact.out : 2 ≤ n)
variable {f : Twisted m r →* Twisted n r}
    (F : Slice (Fact.out : 2 ≤ m) (Fact.out : 2 ≤ n) f)

abbrev image (b : RootCurve m r) : RootCurve n r :=
  (atlas n r).point ((onCurve F).obj (point b))

theorem change_exists {b d : RootCurve m r} (a : b ⟶ d) :
    ∃ u : image F b ⟶ image F d, (onCurve F).map (jump a) = jump u :=
  on_charted (liftData F) (show Vertical (jump a) from ⟨a,rfl⟩)

def changeMap {b d : RootCurve m r} (a : b ⟶ d) : image F b ⟶ image F d :=
  (change_exists F a).choose

theorem change_jump {b d : RootCurve m r} (a : b ⟶ d) :
    (onCurve F).map (jump a) = jump (changeMap F a) := (change_exists F a).choose_spec

omit [NeZero r] in
theorem jump_comp {b d e : RootCurve m r} (a : b ⟶ d) (c : d ⟶ e) :
    jump (a ≫ c) = jump a ≫ jump c := (atlas m r).jump_comp a c

omit [NeZero r] in
theorem jump_id (b : RootCurve m r) : jump (𝟙 b) = 𝟙 (point b) :=
  (atlas m r).jump_id b

def mapCurves : RootCurve m r ⥤ RootCurve n r where
  obj := image F
  map := changeMap F
  map_id b := by
    apply jump_injective
    rw [← change_jump,jump_id,jump_id,(onCurve F).map_id]
    rfl
  map_comp a b := by
    apply jump_injective
    rw [← change_jump,jump_comp,jump_comp,← change_jump,← change_jump,(onCurve F).map_comp]

def branch (x : Room m r) : image F x.base ⟶ (target F x).base :=
  (toTarget_vertical F x).choose

theorem branch_jump (x : Room m r) : toTarget F x = jump (branch F x) :=
  (toTarget_vertical F x).choose_spec

def changes (x y : Room m r) (a : x.base ⟶ y.base) :
    Room.From (target F x) (target F y) :=
  ⟨f (Room.code x y a).val,
    (F.act _ y.label).symm.trans (congrArg F.lift (Room.code x y a).property)⟩

def liftedChange (x y : Room m r) (a : x.base ⟶ y.base) :
    (target F x).base ⟶ (target F y).base :=
  Room.decode (target F x) (target F y) (changes F x y a)

theorem lifted_code (x y : Room m r) (a : x.base ⟶ y.base) :
    (Room.code (target F x) (target F y) (liftedChange F x y a)).val =
      f (Room.code x y a).val :=
  congrArg Subtype.val ((Room.decode _ _).symm_apply_apply (changes F x y a))

theorem branch_square (x y : Room m r) (a : x.base ⟶ y.base) :
    changeMap F a ≫ branch F y = branch F x ≫ liftedChange F x y a := by
  have k := target_track F x y (jump a) (jump (liftedChange F x y a)) (by
    rw [path_jump,path_jump,lifted_code])
  apply jump_injective
  rw [jump_comp,jump_comp,← change_jump,← branch_jump,← branch_jump]
  exact k

end LeanK6.Divisibility.RootSpace
end

