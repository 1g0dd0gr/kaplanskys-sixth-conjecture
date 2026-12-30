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
public import LeanK6.Divisibility.DiagonalAction.ActionTensor

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.DiagonalAction
open CategoryTheory MonoidalCategory Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.External LeanK6.TraceBounds.Plank
open LeanK6.Statements.Fusion LeanK6.IntegralTensors.RegularMeridian LeanK6.RegularTrace
open scoped Kronecker TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

variable {K H E : Type} [Field K] [Ring H] [HopfAlgebra K H] [Ring E] [HopfAlgebra K E]
local notation "𝓒" => RepCat K H
local notation "𝓔" => RepCat K E
open LeanK6.TraceBounds.Diagonal
open LeanK6.TraceBounds.Plank.SurfaceSummands
variable {n : ℕ} {d : Fin n → ℕ} (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
  (be : Basis (BlockIx d × BlockIx d) K E) (hbe : Fits be (times (matrixTable d) (matrixTable d)))
  (he : read be = grid (read b) (cop (read b))) [hd : ∀ i, NeZero (d i)]
local notation "B₀" => diagonal b hb be hbe
local notation "U₀" => fixed b hb be hbe he (𝟙_ 𝓒)

open ProductCenter
open scoped Matrix

local notation "X₀" => input b hb be hbe
local notation "L₀" => operator b hb hs be hbe he
local notation "τ" => target b hb hs be hbe he

variable {X Y : RepCat K H}

def dualHom (f : Y ⟶ X) : dualRep X ⟶ dualRep Y :=
  RepCat.ofMat (RepCat.mat (X := Y) (Y := X) f)ᵀ (Rep.transpose Y.ρ X.ρ (RepCat.maps f))

def externalSplit (f : Y ⟶ X) (g : X ⟶ Y) : X₀ X ⟶ X₀ Y :=
  outerMap b hb be hbe (inputPair X) (inputPair Y) (dualHom f ⊗ₜ[K] g)

local notation "δ" => externalSplit b hb be hbe

omit hd in
theorem split_matrix (f : Y ⟶ X) (g : X ⟶ Y) :
    RepCat.mat (δ f g) = (RepCat.mat f)ᵀ ⊗ₖ RepCat.mat g :=
  outerMap_pure b hb be hbe (X := inputPair X) (Y := inputPair Y) (dualHom f) g

omit hd in
theorem eval_natural (f : Y ⟶ X) :
    dualHom f ▷ Y ≫ leftEval Y = dualRep X ◁ f ≫ leftEval X := by
  apply RepCat.hom_ext
  ext ⟨⟩ ⟨x,y⟩
  change (Rep.down K Y.V * ((RepCat.mat f)ᵀ ⊗ₖ (1 : Matrix Y.V Y.V K))) () (x,y) =
    (Rep.down K X.V * ((1 : Matrix X.V X.V K) ⊗ₖ RepCat.mat f)) () (x,y)
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Rep.down,Matrix.one_apply]

omit hd in
theorem contract_natural {Z : 𝓒} (f : Y ⟶ X) (g : X ⟶ Y) (k : Z ⟶ 𝟙_ 𝓒) :
    ((dualHom f ⊗ₘ 𝟙 Z) ⊗ₘ g) ≫ contract Y k =
    (dualRep X ⊗ Z) ◁ (g ≫ f) ≫ contract X k := by
  let p (U : 𝓒) := dualRep U ◁ k ≫ (ρ_ (dualRep U)).hom
  have h : dualHom f ▷ Z ≫ p Y = p X ≫ dualHom f := by
    dsimp only [p]
    rw [← whisker_exchange_assoc,rightUnitor_naturality,Category.assoc]
  have c (U : 𝓒) : contract U k = p U ▷ U ≫ leftEval U := by
    simp only [p,contract,comp_whiskerRight,Category.assoc]
  rw [c,c,tensorHom_id,tensorHom_comp_whiskerRight_assoc,h,tensorHom_def'_assoc,
    comp_whiskerRight,Category.assoc,eval_natural,← whisker_exchange_assoc,
    whiskerLeft_comp,Category.assoc]

local notation "α₀" => assocIso b hb be hbe he
local notation "A" => fixed b hb be hbe he
local notation "J" => externalIso b hb be hbe
local notation "β" => diagonalBeta b hb hs be hbe he

theorem precomp (f : Y ⟶ X) (g : X ⟶ Y) :
    (U₀).map ((δ f g) ▷ B₀) ≫ τ Y =
      (α₀ (X₀ X) B₀ (𝟙_ 𝓒)).hom ≫ (J (inputPair X) ((U₀).obj (B₀))).hom ≫
      (dualRep X ⊗ (U₀).obj (B₀)) ◁ (g ≫ f) ≫ contract X β := by
  let Z := (U₀).obj (B₀)
  have n : (A Z).map (δ f g) ≫ (J (inputPair Y) Z).hom =
      (J (inputPair X) Z).hom ≫ ((dualHom f ⊗ₘ 𝟙 Z) ⊗ₘ g) :=
    external_natural b hb be hbe (X := inputPair X) (X' := inputPair Y)
      (dualHom f) g (𝟙 Z)
  rw [target_wrap,← Category.assoc,assoc_left,Category.assoc,wrap]
  erw [← Category.assoc ((A Z).map (δ f g)),n,Category.assoc,contract_natural]
  rfl

omit hd in
theorem tensor_sum {I : Type} [Fintype I] (Z : 𝓒) (f : I → (X ⟶ X)) :
    ∑ i, Z ◁ f i = Z ◁ (∑ i, f i) := by
  have : (tensorLeft Z).Additive := {
    map_add := by
      intro U V g h
      apply RepCat.hom_ext
      change (1 : Matrix Z.V Z.V K) ⊗ₖ (RepCat.mat g + RepCat.mat h) = _
      exact Matrix.kronecker_add _ _ _ }
  exact ((tensorLeft Z).map_sum f Finset.univ).symm

variable {I : Type} [Fintype I] {Z : I → RepCat K H}
    (f : ∀ i, Z i ⟶ X) (g : ∀ i, X ⟶ Z i) (total : ∑ i, g i ≫ f i = 𝟙 X)

include total in
theorem resolution :
    L₀ X = ∑ i, (δ (f i) (g i)) ▷ B₀ ≫ L₀ (Z i) := by
  apply (represent b hb hs be hbe he _).injective
  rw [represent_apply,operator_equation,map_sum]
  simp only [represent_natural]
  simp only [represent_apply,operator_equation]
  simp_rw [precomp]
  rw [← Preadditive.comp_sum,← Preadditive.comp_sum,← Preadditive.sum_comp,
    tensor_sum,total]
  erw [whiskerLeft_id,Category.id_comp,target_wrap,wrap]
  rfl

theorem resolution_precomp {W : 𝓔}
    (h : L₀ X = ∑ i, (δ (f i) (g i)) ▷ B₀ ≫ L₀ (Z i)) (q : W ⟶ B₀) :
    X₀ X ◁ q ≫ L₀ X =
      ∑ i, (δ (f i) (g i)) ▷ W ≫ X₀ (Z i) ◁ q ≫ L₀ (Z i) := by
  rw [h,Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [whisker_exchange_assoc]

section Morphism
variable {ι V W : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W] {t : Table ι} (e : Basis ι K H) (et : Fits e t)
  (R : Action t K V) (S : Action t K W)

def morphism (f : Matrix W V K) (hf : f ∈ arrows R S) :
    General.rep e et R ⟶ General.rep e et S :=
  RepCat.ofMat f (by
    apply (mem_arrows e et _ _ _).mp
    rwa [General.rep_act,General.rep_act])

omit hd in
theorem morphism_mat (f : Matrix W V K) (hf : f ∈ arrows R S) :
    RepCat.mat (morphism e et R S f hf) = f := rfl
end Morphism

end LeanK6.Divisibility.DiagonalAction
end
