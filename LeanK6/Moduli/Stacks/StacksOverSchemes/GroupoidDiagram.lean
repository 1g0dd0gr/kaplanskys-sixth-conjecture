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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.UniversalFamily
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Sites.Descent.IsStack

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory Opposite Bicategory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v

abbrev Site := (CommAlgCat.{0} ℂ)ᵒᵖ

abbrev Base := LocallyDiscrete Siteᵒᵖ

namespace Diagram

abbrev atRing (K : Type) [CommRing K] [Algebra ℂ K] : Base :=
  .mk (op (op (CommAlgCat.of ℂ K)))

abbrev arrow {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    (f : K →ₐ[ℂ] L) : atRing K ⟶ atRing L :=
  (CommAlgCat.ofHom f).op.op.toLoc

variable (F : Base ⥤ᵖ Cat.{v,u}) {r s t w : Base}

def Groupoids : Prop := ∀ r : Base, IsGroupoid (F.obj r)

theorem of_isIso (h : ∀ (r : Base) {x y : F.obj r} (f : x ⟶ y), IsIso f) : Groupoids F :=
  fun r => ⟨fun f => h r f⟩

theorem map₂_self {f : r ⟶ s} (a : f ⟶ f) (x : F.obj r) :
    (F.map₂ a).toNatTrans.app x = 𝟙 ((F.map f).toFunctor.obj x) := by
  rw [show a = 𝟙 f from Subsingleton.elim _ _,F.map₂_id,Cat.Hom₂.id_app]

theorem unitLeft (f : r ⟶ s) (x : F.obj r) :
    (F.mapComp (𝟙 r) f).hom.toNatTrans.app x ≫
      (F.map f).toFunctor.map ((F.mapId r).hom.toNatTrans.app x) =
      𝟙 ((F.map f).toFunctor.obj x) :=
  (F.map₂_left_unitor_app f x).symm.trans (map₂_self F (f := f) (λ_ f).hom x)

theorem unitRight (f : r ⟶ s) (x : F.obj r) :
    (F.mapComp f (𝟙 s)).hom.toNatTrans.app x ≫
      (F.mapId s).hom.toNatTrans.app ((F.map f).toFunctor.obj x) =
      𝟙 ((F.map f).toFunctor.obj x) :=
  (F.map₂_right_unitor_app f x).symm.trans (map₂_self F (f := f) (ρ_ f).hom x)

theorem assoc (f : r ⟶ s) (g : s ⟶ t) (h : t ⟶ w) (x : F.obj r) :
    (F.mapComp f (g ≫ h)).hom.toNatTrans.app x ≫
      (F.mapComp g h).hom.toNatTrans.app ((F.map f).toFunctor.obj x) =
    (F.mapComp (f ≫ g) h).hom.toNatTrans.app x ≫
      (F.map h).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app x) := by
  refine (F.mapComp_assoc_right_hom_app f g h x).trans ?_
  have e := map₂_self F (f := f ≫ g ≫ h) (α_ f g h).inv x
  erw [e,Category.id_comp]

def space (p : Groupoids F) : Space.{u,v} where
  fiber K := F.obj (atRing K)
  cat K := Groupoid.ofIsIso (fun f => (p (atRing K)).all_isIso f)
  pull f := (F.map (arrow f)).toFunctor
  unit K := (F.mapId (atRing K)).hom.toNatTrans
  chain f g := (F.mapComp (arrow f) (arrow g)).hom.toNatTrans

theorem coherent (p : Groupoids F) : (space F p).Coherent where
  unitLeft f x := unitLeft F (arrow f) x
  unitRight f x := unitRight F (arrow f) x
  assoc f g h x := assoc F (arrow f) (arrow g) (arrow h) x

end Diagram

end LeanK6.Divisibility.Algebraic.Fibered
end

