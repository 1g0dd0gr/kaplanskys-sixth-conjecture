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
public import LeanK6.Divisibility.ProductCategories.Realization
public import LeanK6.Divisibility.ProductCategories.RepMonoidalSquare

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter
open CategoryTheory CategoryTheory.Limits
open LeanK6.GroundField Module LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Statements.Fusion LeanK6.TraceBounds.External General
open scoped Kronecker

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 140000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Universal MonoidalOpposite

section
variable {k : Type} [Field k] {A B C D T : Type 1}
  [Category.{0} A] [Category.{0} B] [Category.{0} C] [Category.{0} D] [Category.{0} T]
  [Preadditive A] [Preadditive B] [Preadditive C] [Preadditive D]
  [Linear k A] [Linear k B] [Linear k C] [Linear k D]
  [HasFiniteBiproducts D]
  {S : Type} [Fintype S] (s : Simples k A S)

theorem extendSquare_app (u : T ⥤ Pair k A) (F : Pair k A ⥤ B)
    (ff : (pairRestriction (D := D) k (u ⋙ F)).FullyFaithful)
    (M : Mat_ (Pair k A) ≌ B) [M.functor.Additive] [M.functor.Linear k]
    (i : Mat_.embedding (Pair k A) ⋙ M.functor ≅ F)
    (G : B ⥤ D) (X : Pair k A ⥤ C) (Y : C ⥤ D)
    [G.Additive] [X.Additive] [Y.Additive] [G.Linear k] [X.Linear k] [Y.Linear k]
    (a : F ⋙ G ≅ X ⋙ Y) (z : T) :
    (extendSquare s u F ff M i G X Y a).hom.app ((Mat_.embedding (Pair k A)).obj (u.obj z)) ≫
      (Mat_.embeddingLiftIso Y).hom.app (X.obj (u.obj z)) =
    G.map (i.hom.app (u.obj z)) ≫ a.hom.app (u.obj z) := by
  rw [← cancel_epi (G.map (i.inv.app (u.obj z)))]
  simp only [extendSquare,Iso.trans_hom,NatTrans.comp_app,Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app,Category.assoc]
  erw [NatTrans.naturality_assoc,extendAlongTensor_app (u ⋙ F) ff]
  simp only [Iso.trans_hom,Iso.trans_inv,Iso.symm_hom,Iso.symm_inv,NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom,Functor.isoWhiskerLeft_inv,Functor.whiskerLeft_app,
    Functor.isoWhiskerRight_hom,Functor.isoWhiskerRight_inv,Functor.whiskerRight_app,
    Functor.associator_hom_app,Functor.associator_inv_app,
    Functor.leftUnitor_hom_app,Functor.leftUnitor_inv_app,
    Iso.refl_inv,NatTrans.id_app,CategoryTheory.Functor.map_id,
    Category.id_comp,Category.comp_id,Category.assoc,
    ← Functor.map_comp_assoc,Iso.inv_hom_id_app,Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id,Category.id_comp,Category.id_comp,
    Iso.inv_hom_id_app,Category.comp_id]

end

section
open MonoidalCategory Functor.LaxMonoidal
variable {A B C D E F : Type 1}
  [Category.{0} A] [Category.{0} B] [Category.{0} C]
  [Category.{0} D] [Category.{0} E] [Category.{0} F]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory F]

theorem isMonoidal_of_whiskerRight {U V : A ⥤ B} [U.LaxMonoidal] [V.LaxMonoidal]
    (a : U ⟶ V) (N : B ⥤ C) [N.Monoidal] [N.Faithful]
    (h : NatTrans.IsMonoidal (Functor.whiskerRight a N)) : NatTrans.IsMonoidal a := by
  constructor
  · apply N.map_injective
    apply (cancel_epi (ε N)).mp
    rw [N.map_comp,← Category.assoc]
    exact h.unit
  · intro X Y
    apply N.map_injective
    apply (cancel_epi (μ N (U.obj X) (U.obj Y))).mp
    rw [N.map_comp,N.map_comp,← Category.assoc,← μ_natural_assoc]
    exact h.tensor X Y

theorem compatibleSquare (I : A ⥤ B) (X : A ⥤ C) (W : B ⥤ D) (J : C ⥤ D) (M : B ⥤ E)
    (N : D ⥤ F) (G : E ⥤ F) (U : A ⥤ E) (Y : C ⥤ F)
    [I.Monoidal] [X.Monoidal] [W.Monoidal] [J.Monoidal]
    [M.Monoidal] [N.Monoidal] [G.Monoidal] [U.Monoidal] [Y.Monoidal] [N.Faithful]
    (a : I ⋙ M ≅ U) (b : J ⋙ N ≅ Y) (c : U ⋙ G ≅ X ⋙ Y) (s : M ⋙ G ≅ W ⋙ N)
    [NatTrans.IsMonoidal a.hom] [NatTrans.IsMonoidal b.hom]
    [NatTrans.IsMonoidal c.hom] [NatTrans.IsMonoidal s.hom]
    (e : I ⋙ W ≅ X ⋙ J)
    (h : ∀ Z, s.hom.app (I.obj Z) ≫ N.map (e.hom.app Z) ≫ b.hom.app (X.obj Z) =
      G.map (a.hom.app Z) ≫ c.hom.app Z) : NatTrans.IsMonoidal e.hom := by
  let d := (Functor.associator I W N).hom ≫
    Functor.whiskerLeft I s.inv ≫ (Functor.associator I M G).inv ≫
    Functor.whiskerRight a.hom G ≫ c.hom ≫
    Functor.whiskerLeft X b.inv ≫ (Functor.associator X J N).inv
  have key : Functor.whiskerRight e.hom N = d := by
    apply NatTrans.ext
    funext Z
    simp only [d,NatTrans.comp_app,Functor.associator_hom_app,Functor.associator_inv_app,
      Functor.whiskerLeft_app,Functor.whiskerRight_app,Category.id_comp,Category.comp_id]
    rw [← Category.assoc (G.map _),← h Z]
    simp only [Category.assoc,Iso.hom_inv_id_app,Iso.inv_hom_id_app_assoc]
    erw [Category.comp_id]
  apply isMonoidal_of_whiskerRight e.hom N
  rw [key]
  unfold d
  infer_instance

end

open LeanK6.Ultra

variable {p : ℕ} [Fact p.Prime] {H E : Type} [Ring H] [HopfAlgebra (Local p) H]
  [Ring E] [HopfAlgebra (Local p) E]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (b : Basis (BlockIx d) (Local p) H) (hb : Fits b (matrixTable d))
  (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  (be : Basis (BlockIx d × BlockIx d) (Local p) E)
  (hbe : Fits be (times (matrixTable d) (matrixTable d)))
  (he : read be = grid (read b) (cop (read b)))
  (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A := E)))

local notation "K" => Local p
local notation "𝓔" => RepCat K E

local notation "𝒦" => Center (RepCat K H)
local notation "M" => centerEquivalence b hb hs be hbe he hse
local notation "G" => pairs b hb hs be hbe he hse

local notation "𝓟" => Pair K (RepCat K H)
local notation "P" => Pair K 𝒦
local notation "W" => Functor.mapMat_ (erasePairs K H)
local notation "N" => ordinaryEquivalence b hb be hbe
local notation "V" => Center.forget 𝓔
local notation "X" => erasePairs K H
local notation "I" => Mat_.embedding P
local notation "J" => Mat_.embedding 𝓟
local notation "S" => productForgetSquare b hb hs be hbe he hse
local notation "A" => centerEmbedding b hb hs be hbe he hse
local notation "B" => ordinaryEmbedding b hb be hbe
local notation "C" => forgetSquare b hb hs be hbe he hse

theorem productForgetSquare_app (Z : P) :
    (S).hom.app ((I).obj Z) ≫ (B).hom.app ((X).obj Z) =
      (V).map ((A).hom.app Z) ≫ (C).hom.app Z := by
  let := repSums K E
  let := finiteSums be hbe hse
  let := finiteSums b hb hs
  have : (M).functor.Additive := inferInstanceAs (Mat_.lift G).Additive
  have : (M).functor.Linear K := inferInstanceAs ((Mat_.lift G).Linear K)
  exact extendSquare_app (centerSimples b hb hs).2 (pairing K 𝒦) (G)
    (centerFull b hb hs be hbe he hse) (M) (Mat_.embeddingLiftIso G) (Center.forget 𝓔)
    (erasePairs K H) (ordinary b hb be hbe) (forgetSquare b hb hs be hbe he hse) (Z.left,mop Z.right)

local notation "C₀" => centered b hb hs be hbe he hse
local notation "q₀" => plain b hb be hbe he
local notation "O" => ordinary b hb be hbe

def eraseEmbedding : (I) ⋙ (W) ≅ (X) ⋙ (J) := Iso.refl _

theorem eraseEmbedding_monoidal :
    letI := (C₀).structureOn
    letI := (C₀).braided
    letI := (q₀).structureOn
    letI := AdditiveProduct.tensor (M)
    letI := AdditiveProduct.braiding (M)
    letI := AdditiveProduct.tensor (N)
    letI := productForgetMonoidal hs hse b hb be hbe he
    letI := centerEmbeddingBraided b hb hs be hbe he hse
    letI := ordinaryEmbeddingMonoidal b hb be hbe he
    letI := eraseMonoidal b hb hs be hbe he hse
    NatTrans.IsMonoidal (eraseEmbedding (p := p) (H := H)).hom := by
  let := (C₀).structureOn
  let := (C₀).braided
  let := (q₀).structureOn
  let := AdditiveProduct.tensor (M)
  let := AdditiveProduct.braiding (M)
  let := AdditiveProduct.tensor (N)
  let := productForgetMonoidal hs hse b hb be hbe he
  let := centerEmbeddingBraided b hb hs be hbe he hse
  let := ordinaryEmbeddingMonoidal b hb be hbe he
  let := eraseMonoidal b hb hs be hbe he hse
  let := (C₀).monoidal
  let := (q₀).monoidal
  let := AdditiveProduct.forward (M)
  let := AdditiveProduct.forward (N)
  have ha : NatTrans.IsMonoidal (A).hom := centerEmbedding_monoidal b hb hs be hbe he hse
  have hb' : NatTrans.IsMonoidal (B).hom := ordinaryEmbedding_monoidal b hb be hbe he
  have hc : NatTrans.IsMonoidal (C).hom := forgetSquare_monoidal b hb hs be hbe he hse
  have hs' : NatTrans.IsMonoidal (S).hom := productForgetSquare_monoidal hs hse b hb be hbe he
  apply compatibleSquare (I) (X) (W) (J) (M).functor (N).functor (V) (G) (O) (A) (B) (C) (S)
  intro Z
  change (S).hom.app ((I).obj Z) ≫ (N).functor.map (𝟙 _) ≫ _ = _
  erw [(N).functor.map_id,Category.id_comp]
  exact productForgetSquare_app b hb hs be hbe he hse Z

end LeanK6.Divisibility.ProductCenter
end
