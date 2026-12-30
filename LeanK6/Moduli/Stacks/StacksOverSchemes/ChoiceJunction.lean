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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.ChoiceMap

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
set_option synthInstance.maxSize 7000

universe u v
open Topology Set Filter

variable {P Q : Presentation} {X : Space.{u,v}}
  {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]

namespace Choice

theorem along_eq {U : Affine} (a : Family X U) (φ : K →ₐ[ℂ] L)
    {x y : U.Pt K} {x' y' : U.Pt L} (h : x = y)
    (hx : Affine.push φ x = x') (hy : Affine.push φ y = y') :
    inv (a.along φ x x' hx) ≫ (X.pull φ).map (eqToHom (congrArg a.obj h)) ≫
      a.along φ y y' hy = eqToHom (congrArg a.obj (show x' = y' by rw [← hx,← hy,h])) := by
  subst y x' y'
  rw [eqToHom_refl,CategoryTheory.Functor.map_id,Category.id_comp,IsIso.inv_hom_id,eqToHom_refl]

variable (a : Chart P X) (b : Chart Q X)
  (R : Cover b.atlas a.atlas P.dim) (S : Cover a.atlas b.atlas Q.dim)

def junction (x : R.W.Pt K) (y : S.W.Pt K) (h : R.p.app x = S.z.app y) :
    b.atlas.obj (R.z.app x) ⟶ b.atlas.obj (S.p.app y) :=
  R.iso.app x ≫ eqToHom (congrArg a.atlas.obj h) ≫ S.iso.app y

theorem junction_push (φ : K →ₐ[ℂ] L) (x : R.W.Pt K) (y : S.W.Pt K)
    (h : R.p.app x = S.z.app y) :
    inv (b.atlas.along φ _ _ (R.z.push_app φ x)) ≫
      (X.pull φ).map (junction a b R S x y h) ≫
        b.atlas.along φ _ _ (S.p.push_app φ y) =
    junction a b R S (Affine.push φ x) (Affine.push φ y)
      (by rw [← R.p.push_app,← S.z.push_app,h]) := by
  rw [junction,Functor.map_comp,Functor.map_comp,Category.assoc,← Category.assoc,R.iso.left]
  rw [junction,← along_eq a.atlas φ h (R.p.push_app φ x) (S.z.push_app φ y)]
  simp only [Category.assoc,S.iso.natural]

def joiningArrows : NaturalMap (Affine.fiber R.p S.z) Q.R where
  app w := b.encode (junction a b R S (Affine.left (Affine.forget w))
    (Affine.right (Affine.forget w)) (Affine.compatible w))
  push_app φ w := by
    rw [b.push_encode φ _ (R.z.push_app φ (Affine.left (Affine.forget w)))
      (S.p.push_app φ (Affine.right (Affine.forget w))),junction_push]
    rfl

theorem junction_continuous {T : Type} [TopologicalSpace T]
    {x : T → R.W.C} {y : T → S.W.C} (hx : Continuous x) (hy : Continuous y)
    (h : ∀ t, R.p.map (x t) = S.z.map (y t)) :
    Continuous fun t => b.encode (junction a b R S (x t) (y t) (h t)) := by
  let w (t : T) := Affine.glue (x t) (y t) (h t)
  have hw : Continuous w := Affine.continuous_glue hx hy h
  have e : (fun t => b.encode (junction a b R S (x t) (y t) (h t))) =
      (joiningArrows a b R S).regular.map ∘ w :=
    funext fun t => ((joiningArrows a b R S).regular_app (w t)).symm
  rw [e]
  exact (joiningArrows a b R S).regular.continuous.comp hw

end Choice
end LeanK6.Divisibility.Algebraic.Fibered
end
