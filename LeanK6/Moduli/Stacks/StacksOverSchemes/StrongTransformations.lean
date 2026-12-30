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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.ProductDiagram
public import LeanK6.Moduli.Stacks.StacksOverSchemes.PairMap
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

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

structure Space.Morphism (X Z : Space.{u,v}) where
  map : ∀ (K : Type) [CommRing K] [Algebra ℂ K], X.fiber K ⥤ Z.fiber K
  base : ∀ {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    (φ : K →ₐ[ℂ] L), map K ⋙ Z.pull φ ⟶ X.pull φ ⋙ map L
  unit : ∀ {K : Type} [CommRing K] [Algebra ℂ K] (x : X.fiber K),
    (base (AlgHom.id ℂ K)).app x ≫
      (map K).map ((X.unit K).app x) = (Z.unit K).app ((map K).obj x)
  chain : ∀ {K L M : Type} [CommRing K] [CommRing L] [CommRing M]
    [Algebra ℂ K] [Algebra ℂ L] [Algebra ℂ M] (φ : K →ₐ[ℂ] L) (ψ : L →ₐ[ℂ] M)
    (x : X.fiber K),
    (base (ψ.comp φ)).app x ≫
      (map M).map ((X.chain φ ψ).app x) =
    (Z.chain φ ψ).app ((map K).obj x) ≫ (Z.pull ψ).map ((base φ).app x) ≫
      (base ψ).app ((X.pull φ).obj x)

namespace Diagram
open Pseudofunctor

variable {F G H : Base ⥤ᵖ Cat.{v,u}} {r s t : Base}

theorem strong_unit (α : StrongTrans F G) (r : Base) (x : F.obj r) :
    (α.naturality (𝟙 r)).inv.toNatTrans.app x ≫
      (α.app r).toFunctor.map ((F.mapId r).hom.toNatTrans.app x) =
      (G.mapId r).hom.toNatTrans.app ((α.app r).toFunctor.obj x) := by
  erw [StrongTrans.naturality_id_inv_app,Category.assoc,← Functor.map_comp,
    Cat.Hom.inv_hom_id_toNatTrans_app,CategoryTheory.Functor.map_id,Category.comp_id]

theorem strong_chain (α : StrongTrans F G) (f : r ⟶ s) (g : s ⟶ t) (x : F.obj r) :
    (α.naturality (f ≫ g)).inv.toNatTrans.app x ≫
      (α.app t).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app x) =
    (G.mapComp f g).hom.toNatTrans.app ((α.app r).toFunctor.obj x) ≫
      (G.map g).toFunctor.map ((α.naturality f).inv.toNatTrans.app x) ≫
      (α.naturality g).inv.toNatTrans.app ((F.map f).toFunctor.obj x) := by
  erw [StrongTrans.naturality_comp_inv_app,Category.assoc,Category.assoc,Category.assoc,
    ← Functor.map_comp,Cat.Hom.inv_hom_id_toNatTrans_app,CategoryTheory.Functor.map_id,Category.comp_id]

def morphism (p : Groupoids F) (q : Groupoids G)
    (α : StrongTrans F G) : Space.Morphism (space F p) (space G q) where
  map K := (α.app (atRing K)).toFunctor
  base f := (α.naturality (arrow f)).inv.toNatTrans
  unit x := strong_unit α _ x
  chain f g x := strong_chain α (arrow f) (arrow g) x

end Diagram

end LeanK6.Divisibility.Algebraic.Fibered
end

