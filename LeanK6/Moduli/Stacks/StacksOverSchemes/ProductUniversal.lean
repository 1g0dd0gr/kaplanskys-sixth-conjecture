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
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered.Diagram
open CategoryTheory Bicategory Pseudofunctor
open scoped CategoryTheory.Prod Classical Pseudofunctor.StrongTrans
set_option synthInstance.maxSize 7000

universe u v

variable {S T F G : Base ⥤ᵖ Cat.{v,u}}

private theorem cell_eval {X Y : Cat.{v,u}} {A B : X ⟶ Y} {a b : A ⟶ B}
    (e : a = b) (x : X) : a.toNatTrans.app x = b.toNatTrans.app x :=
  e ▸ rfl

def pairIso {A B C : Cat.{v,u}} {P Q : A ⥤ B} {R S : A ⥤ C} (p : P ≅ Q)
    (q : R ≅ S) : P.prod' R ≅ Q.prod' S where
  hom := p.hom.prod' q.hom
  inv := p.inv.prod' q.inv
  hom_inv_id := by
    apply NatTrans.ext
    funext x
    exact CategoryTheory.Prod.hom_ext (p.hom_inv_id_app x) (q.hom_inv_id_app x)
  inv_hom_id := by
    apply NatTrans.ext
    funext x
    exact CategoryTheory.Prod.hom_ext (p.inv_hom_id_app x) (q.inv_hom_id_app x)

def pair (p : StrongTrans T F) (q : StrongTrans T G) : T ⟶ product F G where
  app r := ((p.app r).toFunctor.prod' (q.app r).toFunctor).toCatHom
  naturality f := Cat.Hom.isoMk
    (pairIso (Cat.Hom.toNatIso (p.naturality f)) (Cat.Hom.toNatIso (q.naturality f)))
  naturality_naturality {r s f g} η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [show η = 𝟙 f from Subsingleton.elim _ _,T.map₂_id,(product F G).map₂_id,
      id_whiskerRight,whiskerLeft_id,Category.id_comp,Category.comp_id]
  naturality_id r := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact CategoryTheory.Prod.hom_ext
      (cell_eval (p.naturality_id r) x) (cell_eval (q.naturality_id r) x)
  naturality_comp f g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact CategoryTheory.Prod.hom_ext
      (cell_eval (p.naturality_comp f g) x) (cell_eval (q.naturality_comp f g) x)

def left (a : StrongTrans T (product F G)) : T ⟶ F where
  app r := a.app r ≫ (CategoryTheory.Prod.fst (F.obj r) (G.obj r)).toCatHom
  naturality {r s} f := whiskerRightIso (a.naturality f)
    (CategoryTheory.Prod.fst (F.obj s) (G.obj s)).toCatHom
  naturality_naturality {r s f g} η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [show η = 𝟙 f from Subsingleton.elim _ _,T.map₂_id,F.map₂_id,
      id_whiskerRight,whiskerLeft_id,Category.id_comp,Category.comp_id]
  naturality_id r := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact congrArg _root_.Prod.fst (cell_eval (a.naturality_id r) x)
  naturality_comp f g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact congrArg _root_.Prod.fst (cell_eval (a.naturality_comp f g) x)

def right (a : StrongTrans T (product F G)) : T ⟶ G where
  app r := a.app r ≫ (CategoryTheory.Prod.snd (F.obj r) (G.obj r)).toCatHom
  naturality {r s} f := whiskerRightIso (a.naturality f)
    (CategoryTheory.Prod.snd (F.obj s) (G.obj s)).toCatHom
  naturality_naturality {r s f g} η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [show η = 𝟙 f from Subsingleton.elim _ _,T.map₂_id,G.map₂_id,
      id_whiskerRight,whiskerLeft_id,Category.id_comp,Category.comp_id]
  naturality_id r := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact congrArg _root_.Prod.snd (cell_eval (a.naturality_id r) x)
  naturality_comp f g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact congrArg _root_.Prod.snd (cell_eval (a.naturality_comp f g) x)

theorem left_pair (p : StrongTrans T F) (q : StrongTrans T G) :
    left (pair p q) = p := rfl

theorem right_pair (p : StrongTrans T F) (q : StrongTrans T G) :
    right (pair p q) = q := rfl

theorem pair_left_right (a : StrongTrans T (product F G)) :
    pair (left a) (right a) = a := rfl

def productHomEquiv (T F G : Base ⥤ᵖ Cat.{v,u}) :
    StrongTrans T (product F G) ≃ StrongTrans T F × StrongTrans T G where
  toFun a := (left a,right a)
  invFun p := pair p.1 p.2
  left_inv := pair_left_right
  right_inv _ := rfl

theorem pair_obj (p : StrongTrans T F) (q : StrongTrans T G) (r : Base) (x : T.obj r) :
    ((pair p q).app r).toFunctor.obj x =
      ((p.app r).toFunctor.obj x,(q.app r).toFunctor.obj x) := rfl

theorem pair_map (p : StrongTrans T F) (q : StrongTrans T G) (r : Base)
    {x y : T.obj r} (h : x ⟶ y) :
    ((pair p q).app r).toFunctor.map h =
      (p.app r).toFunctor.map h ×ₘ (q.app r).toFunctor.map h := rfl

theorem pair_naturality (p : StrongTrans T F) (q : StrongTrans T G) {r s : Base}
    (f : r ⟶ s) (x : T.obj r) :
    ((pair p q).naturality f).hom.toNatTrans.app x =
      (p.naturality f).hom.toNatTrans.app x ×ₘ (q.naturality f).hom.toNatTrans.app x := rfl

theorem pair_naturality_inv (p : StrongTrans T F) (q : StrongTrans T G) {r s : Base}
    (f : r ⟶ s) (x : T.obj r) :
    ((pair p q).naturality f).inv.toNatTrans.app x =
      (p.naturality f).inv.toNatTrans.app x ×ₘ (q.naturality f).inv.toNatTrans.app x := rfl

theorem pair_precomp (a : StrongTrans S T) (p : StrongTrans T F) (q : StrongTrans T G) :
    StrongTrans.vcomp a (pair p q) = pair (StrongTrans.vcomp a p) (StrongTrans.vcomp a q) := rfl

section Modifications

variable {p p' : T ⟶ F} {q q' : T ⟶ G} {a b : T ⟶ product F G}

def pairModification (μ : p ⟶ p') (ν : q ⟶ q') :
    pair p q ⟶ pair p' q' where
  as := {
    app r := Cat.Hom₂.ofNatTrans
      ((μ.as.app r).toNatTrans.prod' (ν.as.app r).toNatTrans)
    naturality f := by
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      exact CategoryTheory.Prod.hom_ext
        (cell_eval (μ.as.naturality f) x) (cell_eval (ν.as.naturality f) x) }

def leftModification (μ : a ⟶ b) : left a ⟶ left b where
  as := {
    app r := μ.as.app r ▷ (CategoryTheory.Prod.fst (F.obj r) (G.obj r)).toCatHom
    naturality f := by
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      exact congrArg _root_.Prod.fst (cell_eval (μ.as.naturality f) x) }

def rightModification (μ : a ⟶ b) : right a ⟶ right b where
  as := {
    app r := μ.as.app r ▷ (CategoryTheory.Prod.snd (F.obj r) (G.obj r)).toCatHom
    naturality f := by
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      exact congrArg _root_.Prod.snd (cell_eval (μ.as.naturality f) x) }

theorem pairModification_app (μ : p ⟶ p') (ν : q ⟶ q') (r : Base) (x : T.obj r) :
    ((pairModification μ ν).as.app r).toNatTrans.app x =
      (μ.as.app r).toNatTrans.app x ×ₘ (ν.as.app r).toNatTrans.app x := rfl

end Modifications

def productComparison (T F G : Base ⥤ᵖ Cat.{v,u}) :
    (T ⟶ product F G) ⥤ (T ⟶ F) × (T ⟶ G) where
  obj a := (left a,right a)
  map μ := leftModification μ ×ₘ rightModification μ
  map_id _ := rfl
  map_comp _ _ := rfl

def productPairing (T F G : Base ⥤ᵖ Cat.{v,u}) :
    (T ⟶ F) × (T ⟶ G) ⥤ (T ⟶ product F G) where
  obj a := pair a.1 a.2
  map μ := pairModification μ.1 μ.2
  map_id _ := rfl
  map_comp _ _ := rfl

def productHomEquivalence (T F G : Base ⥤ᵖ Cat.{v,u}) :
    (T ⟶ product F G) ≌ (T ⟶ F) × (T ⟶ G) where
  functor := productComparison T F G
  inverse := productPairing T F G
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp x := by
    change (productComparison T F G).map (𝟙 x) ≫ 𝟙 _ = _
    rw [CategoryTheory.Functor.map_id,Category.id_comp]

private theorem strongTrans_ext {a b : StrongTrans T F} (h : a.app = b.app)
    (k : ∀ {r s : Base} (f : r ⟶ s), HEq (a.naturality f) (b.naturality f)) : a = b := by
  cases a with
  | mk φ n _ _ _ =>
    cases b with
    | mk ψ m _ _ _ =>
      change φ = ψ at h
      subst ψ
      have e : @n = @m := by
        funext r s f
        exact eq_of_heq (k f)
      subst m
      rfl

private theorem vcomp_id (a : StrongTrans T F) :
    StrongTrans.vcomp a (StrongTrans.id F) = a := by
  refine strongTrans_ext rfl ?_
  intro r s f
  apply heq_of_eq
  apply Iso.ext
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  change 𝟙 _ ≫ (a.naturality f).hom.toNatTrans.app x ≫ 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp

def productFst (F G : Base ⥤ᵖ Cat.{v,u}) : product F G ⟶ F :=
  left (StrongTrans.id (product F G))

def productSnd (F G : Base ⥤ᵖ Cat.{v,u}) : product F G ⟶ G :=
  right (StrongTrans.id (product F G))

theorem comp_productFst (a : T ⟶ product F G) : a ≫ productFst F G = left a :=
  congrArg left (vcomp_id a)

theorem comp_productSnd (a : T ⟶ product F G) : a ≫ productSnd F G = right a :=
  congrArg right (vcomp_id a)

theorem product_universal (p : T ⟶ F) (q : T ⟶ G) :
    ∃! a : T ⟶ product F G, a ≫ productFst F G = p ∧ a ≫ productSnd F G = q := by
  refine ⟨pair p q,⟨comp_productFst _,comp_productSnd _⟩,?_⟩
  rintro a ⟨h,k⟩
  rw [comp_productFst] at h
  rw [comp_productSnd] at k
  rw [← h,← k,pair_left_right]

theorem productHomEquiv_apply (a : T ⟶ product F G) :
    productHomEquiv T F G a = (a ≫ productFst F G,a ≫ productSnd F G) :=
  _root_.Prod.ext (comp_productFst a).symm (comp_productSnd a).symm

theorem productHomEquiv_natural (b : S ⟶ T) (a : T ⟶ product F G) :
    productHomEquiv S F G (b ≫ a) = (b ≫ left a,b ≫ right a) := rfl

theorem productComparison_obj (a : T ⟶ product F G) :
    (productComparison T F G).obj a = (a ≫ productFst F G,a ≫ productSnd F G) :=
  productHomEquiv_apply a

end LeanK6.Divisibility.Algebraic.Fibered.Diagram
end
