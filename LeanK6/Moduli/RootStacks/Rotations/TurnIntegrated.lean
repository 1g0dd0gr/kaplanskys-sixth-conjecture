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

public import LeanK6.Moduli.RootStacks.Rotations.TurnLift
public import LeanK6.Moduli.RootStacks.Rotations.TurnTransport

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Turning
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter
open Refinement

variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [CommGroup M] [CommGroup N]
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open RootForms.Refinement
open CategoryTheory Orbifold RootSpace Moduli.RootCurve
open scoped CategoryTheory.Prod
local notation "h₃" => (by decide : 2 ≤ 3)
local instance : Fact (2 ≤ 3) := ⟨h₃⟩
variable {C D : Tree 3}

open LeanK6.PeriodMaps.Harmonic
variable [NeZero r]

def markingValue (x : (rootAtlas 3 r).Orb) : (rootAtlas 3 r).Orb :=
  rootPoint (mirror (rootValue x))

theorem marking_eq (x : Point (labelled 3 r)) :
    (Point.map (labelMove r) ⋙ rootModel h₃).obj x =
      markingValue ((rootResolution h₃).proj.obj x) :=
  congrArg rootPoint (turnover_proj x.lift)

theorem forget_jump {p q : Stable 3 r} {g : Gauge 3 r} (e : rotate g q = p)
    (h : g = 1) (k : rootPoint p = rootPoint q) : rootJump g e = eqToHom k := by
  subst g
  exact root_jump_eq (congrArg rootValue k)

theorem lifted_identity {p q : Labelled 3 r} (g : Twisted 3 r) (d : p.proj = q.proj)
    (h : (rootModel h₃).map (modelEdge p q g) = eqToHom (congrArg rootPoint d)) :
    turns 3 r g = 1 ∧ g • q = p := by
  have v := (root_model_map h₃ p q g).symm
  rw [h,← root_jump_eq d] at v
  exact v.symm ▸ root_jump_lift h₃ p q 1 ((rotate_one _).trans d.symm)

theorem turn_identity (p q : Labelled 3 r) (g : Twisted 3 r)
    (e : rootPoint p.proj = rootPoint q.proj)
    (h : (rootModel h₃).map (modelEdge p q g) = eqToHom e)
    (a : rootPoint (turnover p).proj = rootPoint (turnover q).proj) :
    (rootModel h₃).map (modelEdge (turnover p) (turnover q) (turnFour r g)) = eqToHom a := by
  obtain ⟨d,b⟩ := lifted_identity (p:=p) (q:=q) g (congrArg rootValue e) h
  have j : turnFour r g • turnover q = turnover p :=
    (turnover_act _ _).symm.trans (congrArg turnover b)
  rw [root_model_jump h₃ _ j]
  exact forget_jump _ (by rw [← turnGauge_turns,d,map_one]) _

def markingProjection (r : ℕ) [NeZero r] :
    Presentations.ResolutionMap.Lift (rootResolution h₃)
      (Point.map (labelMove r) ⋙ rootModel h₃) where
  obj := markingValue
  exact_obj := marking_eq
  equal x y p e h := by
    rw [eqToHom_trans,eqToHom_trans]
    exact turn_identity x.lift y.lift p e h _

def rotation (r : ℕ) [NeZero r] : (rootAtlas 3 r).Orb ⥤ (rootAtlas 3 r).Orb :=
  Transport.present (markingProjection r) (comparedOnRoots r)

theorem rotation_square (r : ℕ) [NeZero r] :
    Point.map (labelMove r) ⋙ rootModel h₃ = rootModel h₃ ⋙ rotation r :=
  Transport.strict (markingProjection r) (comparedOnRoots r)

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
