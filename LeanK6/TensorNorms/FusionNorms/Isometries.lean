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
public import LeanK6.TensorNorms.FusionNorms.General
public import LeanK6.TensorNorms.FusionNorms.Pivotal

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 140000

namespace LeanK6.Statements.Fusion
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u

namespace AtUnit

variable {C 𝒞 : Type*} [Category* C] [Category* 𝒞] [MonoidalCategory C] [MonoidalCategory 𝒞]
  (G : C ⥤ 𝒞) [G.Monoidal] {X Y : C}

@[instance_reducible]
def pairing (E : ExactPairing X Y) : ExactPairing (G.obj X) (G.obj Y) where
  coevaluation' := ε G ≫ G.map E.coevaluation' ≫ δ G X Y
  evaluation' := μ G Y X ≫ G.map E.evaluation' ≫ η G
  coevaluation_evaluation' := by
    have h := congrArg (fun f : Y ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ Y =>
      G.obj Y ◁ ε G ≫ μ G _ _ ≫ G.map f ≫ δ G _ _ ≫ η G ▷ G.obj Y)
      E.coevaluation_evaluation'
    simpa only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator_inv,
      Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_leftUnitor_inv,
      Category.assoc, Functor.Monoidal.μ_δ_assoc,
      Functor.Monoidal.whiskerLeft_ε_η_assoc, Functor.Monoidal.whiskerRight_ε_η,
      Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight] using h
  evaluation_coevaluation' := by
    have h := congrArg (fun f : 𝟙_ C ⊗ X ⟶ X ⊗ 𝟙_ C =>
      ε G ▷ G.obj X ≫ μ G _ _ ≫ G.map f ≫ δ G _ _ ≫ G.obj X ◁ η G)
      E.evaluation_coevaluation'
    simpa only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_rightUnitor_inv,
      Category.assoc, Functor.Monoidal.μ_δ_assoc,
      Functor.Monoidal.whiskerRight_ε_η_assoc, Functor.Monoidal.whiskerLeft_ε_η,
      Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight] using h

def equivalence (E : ExactPairing X Y) (Z : C) :
    (G.obj Y ⟶ G.obj Z) ≃ (G.obj (𝟙_ C) ⟶ G.obj (X ⊗ Z)) :=
  letI := pairing G E
  (Iso.homCongr (ρ_ (G.obj Y)).symm (Iso.refl _)).trans <|
    (tensorLeftHomEquiv (𝟙_ 𝒞) (G.obj X) (G.obj Y) (G.obj Z)).trans
      (Iso.homCongr (Functor.Monoidal.εIso G) (Functor.Monoidal.μIso G _ _))

theorem equivalence_apply (E : ExactPairing X Y) (Z : C) (f : G.obj Y ⟶ G.obj Z) :
    equivalence G E Z f = G.map E.coevaluation' ≫ δ G X Y ≫ (𝟙 _ ⊗ₘ f) ≫ μ G X Z := by
  let e := ε G ≫ G.map E.coevaluation' ≫ δ G X Y
  change η G ≫ ((λ_ (𝟙_ 𝒞)).inv ≫ e ▷ (𝟙_ 𝒞) ≫ (α_ _ _ _).hom ≫
    G.obj X ◁ ((ρ_ (G.obj Y)).hom ≫ f ≫ 𝟙 _)) ≫ μ G X Z = _
  have h : (λ_ (𝟙_ 𝒞)).inv ≫ e ▷ (𝟙_ 𝒞) ≫ (α_ _ _ _).hom ≫
      G.obj X ◁ ((ρ_ (G.obj Y)).hom ≫ f ≫ 𝟙 _) = e ≫ G.obj X ◁ f := by monoidal
  rw [h]
  simp only [e, Category.assoc, Functor.Monoidal.η_ε_assoc, id_tensorHom]

theorem equivalence_symm (E : ExactPairing X Y) (Z : C) (g : G.obj (𝟙_ C) ⟶ G.obj (X ⊗ Z)) :
    (equivalence G E Z).symm g = G.map (ρ_ Y).inv ≫ δ G Y (𝟙_ C) ≫
    (𝟙 _ ⊗ₘ g) ≫ μ G Y (X ⊗ Z) ≫
      G.map ((α_ Y X Z).inv ≫ E.evaluation' ▷ Z ≫ (λ_ Z).hom) := by
  change (ρ_ (G.obj Y)).inv ≫ (G.obj Y ◁ (ε G ≫ g ≫ δ G X Z) ≫
    (α_ _ _ _).inv ≫ (μ G Y X ≫ G.map E.evaluation' ≫ η G) ▷ G.obj Z ≫
    (λ_ (G.obj Z)).hom) ≫ 𝟙 _ = _
  simp only [Functor.map_comp, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_rightUnitor_inv, Functor.Monoidal.map_leftUnitor,
    Functor.Monoidal.map_whiskerRight, id_tensorHom, whiskerLeft_comp, comp_whiskerRight,
    Category.comp_id, Category.assoc, Functor.Monoidal.μ_δ_assoc]

end AtUnit

open LeanK6.GroundField CategoryTheory.Limits LeanK6.Ultra LeanK6.Orthogonal LeanK6.Exhaust

variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
  {𝒦 : Type u} [Category.{v} 𝒦] [Preadditive 𝒦] [Linear (Local p) 𝒦] {S : Type} [Fintype S]
  [MonoidalCategory 𝒦] [HasFiniteBiproducts 𝒦] {T : Simples (Local p) 𝒦 S} {D : TwoSided 𝒦}
  {F : 𝒦 ⥤ Center (RepCat (Local p) H)}


variable [F.Monoidal]
local notation "𝓖" => F ⋙ Center.forget (RepCat (Local p) H)

section Bend

omit [Preadditive 𝒦] [Linear (Local p) 𝒦] [HasFiniteBiproducts 𝒦] in
theorem composite_tensor {X Y Z W : 𝒦} (f : (F.obj X).1 ⟶ (F.obj Y).1)
    (g : (F.obj Z).1 ⟶ (F.obj W).1) :
    δ 𝓖 X Z ≫ (f ⊗ₘ g) ≫ μ 𝓖 Y W = tensorC F f g := by
  change ((δ F X Z).f ≫ 𝟙 _) ≫ (f ⊗ₘ g) ≫ (𝟙 _ ≫ (μ F Y W).f) = _
  rw [Category.comp_id, Category.id_comp]
  rfl

variable (D F) in
def TwoSided.bend (X Y : 𝒦) :
    ((F.obj X).1 ⟶ (F.obj Y).1) ≃
      ((F.obj (𝟙_ 𝒦)).1 ⟶ (F.obj (D.dual X ⊗ Y)).1) :=
  AtUnit.equivalence 𝓖 (D.right X) Y

omit [Preadditive 𝒦] [Linear (Local p) 𝒦] [HasFiniteBiproducts 𝒦] in
theorem TwoSided.bend_apply {X Y : 𝒦} (f : (F.obj X).1 ⟶ (F.obj Y).1) :
    D.bend F X Y f = (𝓖).map (D.coevR X) ≫ tensorC F (𝟙 (F.obj (D.dual X)).1) f := by
  refine (AtUnit.equivalence_apply 𝓖 (D.right X) Y f).trans ?_
  rw [← composite_tensor]
  rfl

omit [Preadditive 𝒦] [Linear (Local p) 𝒦] [HasFiniteBiproducts 𝒦] in
theorem TwoSided.bend_symm {X Y : 𝒦} (g : (F.obj (𝟙_ 𝒦)).1 ⟶ (F.obj (D.dual X ⊗ Y)).1) :
    (D.bend F X Y).symm g = (𝓖).map (ρ_ X).inv ≫
      tensorC F (𝟙 (F.obj X).1) g ≫
      (𝓖).map ((α_ X (D.dual X) Y).inv ≫ D.evR X ▷ Y ≫ (λ_ Y).hom) := by
  refine (AtUnit.equivalence_symm 𝓖 (D.right X) Y g).trans ?_
  rw [← composite_tensor, Category.assoc (δ _ _ _), Category.assoc]
  rfl

end Bend

namespace ForgottenNorms

variable {c₀ : ℝ} {Q : WordNorms T D F c₀} (E : ForgottenNorms Q)

theorem post (u v w : Expression T.obj.Index) (a : T.word D v ⟶ T.word D w)
    (ha : 0 ≤ Q.r v w a) (f : objC T D F u ⟶ objC T D F v) :
    E.s u v f ≤ E.s u w (f ≫ (𝓖).map a) :=
  (le_add_of_nonneg_left (ha.trans (E.above v w a))).trans (E.comp u v w f _)

theorem pre (u v w : Expression T.obj.Index) (a : T.word D u ⟶ T.word D v)
    (ha : 0 ≤ Q.r u v a) (f : objC T D F v ⟶ objC T D F w) :
    E.s v w f ≤ E.s u w ((𝓖).map a ≫ f) :=
  (le_add_of_nonneg_right (ha.trans (E.above u v a))).trans (E.comp u v w _ f)

theorem post_iso (u v w : Expression T.obj.Index) (e : T.word D v ≅ T.word D w)
    (h : 0 ≤ Q.r v w e.hom ∧ 0 ≤ Q.r w v e.inv) (f : objC T D F u ⟶ objC T D F v) :
    E.s u w (f ≫ (𝓖).map e.hom) = E.s u v f := by
  refine le_antisymm ?_ (E.post u v w _ h.1 f)
  have h' := E.post u w v _ h.2 (f ≫ (𝓖).map e.hom)
  rwa [Category.assoc, ← Functor.map_comp, e.hom_inv_id, (𝓖).map_id, Category.comp_id] at h'

theorem pre_iso (u v w : Expression T.obj.Index) (e : T.word D u ≅ T.word D v)
    (h : 0 ≤ Q.r u v e.hom ∧ 0 ≤ Q.r v u e.inv) (f : objC T D F v ⟶ objC T D F w) :
    E.s u w ((𝓖).map e.hom ≫ f) = E.s v w f := by
  refine le_antisymm ?_ (E.pre u v w _ h.1 f)
  have h' := E.pre v u w _ h.2 ((𝓖).map e.hom ≫ f)
  rwa [← Category.assoc, ← Functor.map_comp, e.inv_hom_id, (𝓖).map_id, Category.id_comp] at h'

variable [BraidedCategory 𝒦] (hQ : Q.Integral)
include hQ

theorem braid_isometry (u v w : Expression T.obj.Index)
    (f : objC T D F u ⟶ objC T D F (v.tensor w)) :
    E.s u (w.tensor v) (f ≫ (𝓖).map (β_ (T.word D v) (T.word D w)).hom) =
      E.s u (v.tensor w) f :=
  E.post_iso u (v.tensor w) (w.tensor v) _ (hQ.braid v w) f

theorem braid_inv_isometry (u v w : Expression T.obj.Index)
    (f : objC T D F u ⟶ objC T D F (w.tensor v)) :
    E.s u (v.tensor w) (f ≫ (𝓖).map (β_ (T.word D v) (T.word D w)).inv) =
      E.s u (w.tensor v) f :=
  E.post_iso u (w.tensor v) (v.tensor w) (β_ _ _).symm (hQ.braid v w).symm f

theorem tensor_id (u v w : Expression T.obj.Index) (g : objC T D F v ⟶ objC T D F w) :
    E.s v w g ≤ E.s (u.tensor v) (u.tensor w) (tensorC F (𝟙 (objC T D F u)) g) := by
  have hid := (hQ.ident u).trans (E.above u u (𝟙 _))
  rw [(𝓖).map_id] at hid
  rw [E.tensor u u v w]
  exact le_add_of_nonneg_left hid

theorem bend_bound (u v : Expression T.obj.Index) (f : objC T D F u ⟶ objC T D F v) :
    E.s u v f ≤ E.s .unit (u.dual.tensor v) (D.bend F (T.word D u) (T.word D v) f) := by
  have h := E.tensor_id hQ u.dual u v f
  refine (h.trans (E.pre .unit (u.dual.tensor u) (u.dual.tensor v) _ (hQ.coev u).2 _)).trans_eq ?_
  exact congrArg (E.s .unit (u.dual.tensor v)) (D.bend_apply (F := F)
    (X := T.word D u) (Y := T.word D v) f).symm

theorem unbend_bound (u v : Expression T.obj.Index)
    (g : objC T D F .unit ⟶ objC T D F (u.dual.tensor v)) :
    E.s .unit (u.dual.tensor v) g ≤ E.s u v ((D.bend F (T.word D u) (T.word D v)).symm g) := by
  let X := T.word D u
  let Y := T.word D v
  have hev : 0 ≤ Q.r ((u.tensor u.dual).tensor v) (.tensor .unit v) (D.evR X ▷ Y) := by
    rw [← tensorHom_id]
    exact (add_nonneg (hQ.ev u).2 (hQ.ident v)).trans
      (Q.tensor (u.tensor u.dual) .unit v v _ _)
  have ha : 0 ≤ Q.r (u.tensor (u.dual.tensor v)) v
      ((α_ X (D.dual X) Y).inv ≫ D.evR X ▷ Y ≫ (λ_ Y).hom) :=
    (add_nonneg ((add_nonneg (hQ.left v).1 hev).trans (Q.comp _ _ _ _ _))
      (hQ.assoc u u.dual v).2).trans (Q.comp _ _ _ _ _)
  have h := E.tensor_id hQ u .unit (u.dual.tensor v) g
  have k := h.trans (E.post (u.tensor .unit) (u.tensor (u.dual.tensor v)) v _ ha _)
  refine (k.trans (E.pre u (u.tensor .unit) v _ (hQ.right u).2 _)).trans_eq ?_
  exact congrArg (E.s u v) (D.bend_symm (F := F) (X := X) (Y := Y) g).symm

theorem bend_isometry (u v : Expression T.obj.Index) (f : objC T D F u ⟶ objC T D F v) :
    E.s .unit (u.dual.tensor v) (D.bend F (T.word D u) (T.word D v) f) = E.s u v f := by
  refine le_antisymm ?_ (E.bend_bound hQ u v f)
  have h := E.unbend_bound hQ u v (D.bend F (T.word D u) (T.word D v) f)
  rwa [Equiv.symm_apply_apply] at h

theorem unbend_isometry (u v : Expression T.obj.Index)
    (g : objC T D F .unit ⟶ objC T D F (u.dual.tensor v)) :
    E.s u v ((D.bend F (T.word D u) (T.word D v)).symm g) = E.s .unit (u.dual.tensor v) g := by
  have h := E.bend_isometry hQ u v ((D.bend F (T.word D u) (T.word D v)).symm g)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

end ForgottenNorms


open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Matrix Module
open scoped Kronecker
attribute [local implicit_reducible] LeanK6.Power.Half.Double.Letter.tensor
  LeanK6.Power.Half.Double.Letter.empty LeanK6.Flag.TensorSlots.State.contra

section Comparison

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (Local p) H}
  {hb : Fits b t} {X Y Z W : 𝒦} {U V R S' : Letter.{0} t (read b)}
  (e : LeanK6.Simple.Iso (img b hb F X) U)
  (e' : LeanK6.Simple.Iso (img b hb F Y) V)
  (k : LeanK6.Simple.Iso (img b hb F Z) R)

omit [Preadditive 𝒦] [Linear (Local p) 𝒦] [HasFiniteBiproducts 𝒦] [MonoidalCategory 𝒦] [F.Monoidal] in
theorem toC_symm_map (a : X ⟶ Y) : ((toC e e').symm ((𝓖).map a)).val = val e e' a := by
  rw [← toC_val e e' a]
  exact congrArg Subtype.val ((toC e e').symm_apply_apply _)

omit [Preadditive 𝒦] [Linear (Local p) 𝒦] [HasFiniteBiproducts 𝒦] [MonoidalCategory 𝒦] [F.Monoidal] in
theorem toC_symm_id : ((toC e e).symm (𝟙 _)).val = 1 := by
  have h := toC_symm_map e e (𝟙 X)
  rwa [(𝓖).map_id, val_id] at h

omit [Preadditive 𝒦] [Linear (Local p) 𝒦] [HasFiniteBiproducts 𝒦] [MonoidalCategory 𝒦] [F.Monoidal] in
theorem toC_symm_comp (f : (F.obj X).1 ⟶ (F.obj Y).1) (g : (F.obj Y).1 ⟶ (F.obj Z).1) :
    ((toC e k).symm (f ≫ g)).val = ((toC e' k).symm g).val * ((toC e e').symm f).val := by
  obtain ⟨f,rfl⟩ := (toC e e').surjective f
  obtain ⟨g,rfl⟩ := (toC e' k).surjective g
  rw [← toC_comp, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

omit [Preadditive 𝒦] [Linear (Local p) 𝒦] [HasFiniteBiproducts 𝒦] in
theorem toC_symm_tensor (k' : LeanK6.Simple.Iso (img b hb F W) S')
    (f : (F.obj X).1 ⟶ (F.obj Y).1) (g : (F.obj Z).1 ⟶ (F.obj W).1) :
    ((toC (isoT e k) (isoT e' k')).symm (tensorC F f g)).val =
      ((toC e e').symm f).val ⊗ₖ ((toC k k').symm g).val := by
  obtain ⟨f,rfl⟩ := (toC e e').surjective f
  obtain ⟨g,rfl⟩ := (toC k k').surjective g
  rw [← toC_tensor, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

omit [Preadditive 𝒦] [Linear (Local p) 𝒦] [HasFiniteBiproducts 𝒦] in
theorem TwoSided.bend_coordinates (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (hF : D.Spherical F) (f : (F.obj X).1 ⟶ (F.obj Y).1) :
    ((toC isoU (isoT (D.isoD hs e) e')).symm (D.bend F X Y f)).val =
      Fus.Central.Wave.bent ((toC e e').symm f).val := by
  rw [TwoSided.bend_apply, toC_symm_comp isoU (isoT (D.isoD hs e) e),
    toC_symm_tensor, toC_symm_id, toC_symm_map, D.val_coevR hs e hF, Fus.Central.Wave.bent_eq]

end Comparison

end LeanK6.Statements.Fusion
end
