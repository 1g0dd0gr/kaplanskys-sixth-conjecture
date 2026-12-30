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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Rechart
public import LeanK6.Moduli.Stacks.StacksOverSchemes.LocalSquare

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v

open Orbifold ChartMaps
open Set Topology Filter

namespace Projection

variable {J : GrothendieckTopology Site} {X Y : StackOnSite.{u,v} J}
    {A D B : Presentation} {K L : Type}
    [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]

abbrev first (X Y : StackOnSite.{u,v} J) :=
  X.pairMap Y X (StackOnSite.forgetTo rfl Y)

variable (a : Chart A X.space) (b : Chart D Y.space) (c : Chart B X.space)
    (R : Cover c.atlas ((first X Y).pair a.atlas b.atlas) (A.dim + D.dim))
    (S : Cover c.atlas a.atlas A.dim)

def forgetSecond : Regular R.W A.U where
  pol i := R.p.pol (Sum.inl i)
  lands _ _ _ x := (Affine.left (R.p.app x)).property

theorem first_along (φ : K →ₐ[ℂ] L) (x : R.W.Pt K) :
    ((first X Y).pair a.atlas b.atlas).along φ _ _ (R.p.push_app φ x) =
      a.atlas.along φ _ _ ((forgetSecond a b c R).push_app φ x) := by
  change ((𝟙 _ ≫ 𝟙 _) ≫ a.atlas.base φ (Affine.left (R.p.app x))) ≫
    eqToHom _ = a.atlas.base φ (Affine.left (R.p.app x)) ≫ eqToHom _
  rw [Category.comp_id,Category.id_comp]

def projectLift : Lift c.atlas a.atlas (forgetSecond a b c R) R.z where
  app x := R.iso.app x
  natural φ x := by
    rw [← first_along a b c R]
    exact R.iso.natural φ x

def junction (x : R.W.Pt K) (y : S.W.Pt K)
    (h : (forgetSecond a b c R).app x = S.p.app y) :
    c.atlas.obj (R.z.app x) ⟶ c.atlas.obj (S.z.app y) :=
  (projectLift a b c R).app x ≫ eqToHom (congrArg a.atlas.obj h) ≫ inv (S.iso.app y)

theorem junction_push (φ : K →ₐ[ℂ] L) (x : R.W.Pt K) (y : S.W.Pt K)
    (h : (forgetSecond a b c R).app x = S.p.app y) :
    inv (c.atlas.along φ _ _ (R.z.push_app φ x)) ≫
      (X.space.pull φ).map (junction a b c R S x y h) ≫
        c.atlas.along φ _ _ (S.z.push_app φ y) =
    junction a b c R S (Affine.push φ x) (Affine.push φ y)
      (by rw [← (forgetSecond a b c R).push_app,← S.p.push_app,h]) := by
  rw [junction,Functor.map_comp,Functor.map_comp,Category.assoc,← Category.assoc,
    (projectLift a b c R).left]
  rw [junction,← Choice.along_eq a.atlas φ h ((forgetSecond a b c R).push_app φ x) (S.p.push_app φ y)]
  simp only [Category.assoc,S.iso.right]

def joiningArrows : NaturalMap (Affine.fiber (forgetSecond a b c R) S.p) B.R where
  app w := c.encode (junction a b c R S (Affine.left (Affine.forget w))
    (Affine.right (Affine.forget w)) (Affine.compatible w))
  push_app φ w := by
    rw [c.push_encode φ _ (R.z.push_app φ (Affine.left (Affine.forget w)))
      (S.z.push_app φ (Affine.right (Affine.forget w))),junction_push]
    rfl

theorem junction_continuous {T : Type} [TopologicalSpace T]
    {x : T → R.W.C} {y : T → S.W.C} (hx : Continuous x) (hy : Continuous y)
    (h : ∀ t, (forgetSecond a b c R).map (x t) = S.p.map (y t)) :
    Continuous fun t => c.encode (junction a b c R S (x t) (y t) (h t)) := by
  let w (t : T) := Affine.glue (x t) (y t) (h t)
  have hw : Continuous w := Affine.continuous_glue hx hy h
  have e : (fun t => c.encode (junction a b c R S (x t) (y t) (h t))) =
      (joiningArrows a b c R S).regular.map ∘ w :=
    funext fun t => ((joiningArrows a b c R S).regular_app (w t)).symm
  rw [e]
  exact (joiningArrows a b c R S).regular.continuous.comp hw

end Projection

end LeanK6.Divisibility.Algebraic.Fibered
end
