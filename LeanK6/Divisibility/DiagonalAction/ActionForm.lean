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
public import LeanK6.Divisibility.DiagonalAction.ActionOperator
public import LeanK6.Divisibility.ProductActions.RDPad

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
set_option maxHeartbeats 270000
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
  (he : read be = grid (read b) (cop (read b)))

open ProductCenter
open scoped Matrix

local notation "X₀" => input b hb be hbe

variable (X Y : RepCat K H)

def dualTensor : dualRep X ⊗ dualRep Y ≅ dualRep (Y ⊗ X) :=
  (RepCat.permIso (X := dualRep (Y ⊗ X)) (Y := dualRep X ⊗ dualRep Y)
    (Equiv.prodComm Y.V X.V) (Rep.reverse Y.ρ X.ρ)).symm

def dualPair : (inputPair X).reversed (inputPair Y) ≅ inputPair (Y ⊗ X) :=
  (Universal.purePair K 𝓒).mapIso ((dualTensor X Y).prod (Iso.refl (Y ⊗ X)))

def inputTensor : X₀ X ⊗ X₀ Y ≅ X₀ (Y ⊗ X) :=
  externalTensor b hb hs be hbe he (inputPair X) (inputPair Y) ≪≫
    (ordinary b hb be hbe).mapIso (dualPair X Y)

theorem inputTensor_mat : RepCat.mat (inputTensor b hb hs be hbe he X Y).hom =
    Rep.shift K (Tile.pack X.V Y.V) := by
  rw [inputTensor,Iso.trans_hom,RepCat.mat_comp,externalTensor_mat]
  have h : RepCat.mat ((ordinary b hb be hbe).mapIso (dualPair X Y)).hom =
      RepCat.mat (dualTensor X Y).hom ⊗ₖ RepCat.mat (𝟙 (Y ⊗ X)) :=
    outerMap_pure b hb be hbe (X := (inputPair X).reversed (inputPair Y))
      (Y := inputPair (Y ⊗ X)) (dualTensor X Y).hom (𝟙 (Y ⊗ X))
  rw [h]
  change (Rep.shift K (Equiv.prodComm X.V Y.V) ⊗ₖ (1 : Matrix (Y.V × X.V) (Y.V × X.V) K)) *
    Rep.shift K (turn X.V X.V Y.V Y.V) = _
  rw [← RepCat.shift_refl,RepCat.shift_kron,RepCat.shift_mul_shift]
  rfl

variable {Z Z' : RepCat K H}
local notation "A" => fixed b hb be hbe he
local notation "B" => acting b hb be hbe he
local notation "J" => externalIso b hb be hbe

def contract (k : Z ⟶ 𝟙_ 𝓒) : (dualRep X ⊗ Z) ⊗ X ⟶ 𝟙_ 𝓒 :=
  (dualRep X ◁ k) ▷ X ≫ (ρ_ (dualRep X)).hom ▷ X ≫ leftEval X

theorem contract_entry (k : Z ⟶ 𝟙_ 𝓒) (x x' : X.V) (z : Z.V) :
    RepCat.mat (contract X k) () ((x,z),x') =
      RepCat.mat k () z * (1 : Matrix X.V X.V K) x x' := by
  change (Rep.down K X.V *
    (Rep.shift K (Equiv.prodPUnit X.V) ⊗ₖ (1 : Matrix X.V X.V K)) *
    (((1 : Matrix X.V X.V K) ⊗ₖ RepCat.mat k) ⊗ₖ (1 : Matrix X.V X.V K))) () ((x,z),x') = _
  rw [Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  simp [Rep.down,Rep.shift,Fintype.sum_prod_type,Matrix.mul_apply,Matrix.one_apply]

def wrap (k : Z ⟶ 𝟙_ 𝓒) : act b hb be hbe (X₀ X) Z ⟶ 𝟙_ 𝓒 :=
  (J (inputPair X) Z).hom ≫ contract X k

theorem wrap_comp (f : Z' ⟶ Z) (k : Z ⟶ 𝟙_ 𝓒) :
    (B (X₀ X)).map f ≫ wrap b hb be hbe X k = wrap b hb be hbe X (f ≫ k) := by
  rw [wrap,← Category.assoc]
  erw [acting_external b hb be hbe he (inputPair X) f]
  simp only [wrap,contract,whiskerLeft_comp,comp_whiskerRight,Category.assoc]
  rfl

theorem dualTensor_mat :
    RepCat.mat (dualTensor X Y).hom = Rep.shift K (Equiv.prodComm X.V Y.V) := rfl

theorem contract_tensor (k : Z ⟶ 𝟙_ 𝓒) :
    (pairAssoc (inputPair X) (inputPair Y) Z).hom ≫ contract X (contract Y k) =
    (((dualTensor X Y).hom ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X)) ≫ contract (Y ⊗ X) k := by
  apply RepCat.hom_ext
  simp only [pairAssoc,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Functor.map_comp,
    RepCat.mat_comp,mat_tensorRight,RepCat.mat_assoc,RepCat.mat_assoc_inv,RepCat.mat_tensor,
    RepCat.mat_id,dualTensor_mat,← RepCat.shift_refl,RepCat.shift_kron,RepCat.shift_mul_shift]
  ext ⟨⟩ ⟨⟨⟨x,y⟩,z⟩,⟨y',x'⟩⟩
  rw [Rep.mul_shift,Rep.mul_shift]
  change RepCat.mat (contract X (contract Y k)) () ((x,((y,z),y')),x') =
    RepCat.mat (contract (Y ⊗ X) k) () (((y,x),z),(y',x'))
  rw [contract_entry,contract_entry,contract_entry]
  change _ = RepCat.mat k () z * (1 : Matrix (Y.V × X.V) (Y.V × X.V) K) (y,x) (y',x')
  rw [← Matrix.one_kronecker_one,Matrix.kronecker_apply,mul_assoc]

theorem wrap_tensor (k : Z ⟶ 𝟙_ 𝓒) :
    (assocIso b hb be hbe he (X₀ X) (X₀ Y) Z).hom ≫
      wrap b hb be hbe X (wrap b hb be hbe Y k) =
    (A Z).map (inputTensor b hb hs be hbe he X Y).hom ≫ wrap b hb be hbe (Y ⊗ X) k := by
  let P := (inputPair X).reversed (inputPair Y)
  let t := (ordinary b hb be hbe).mapIso (dualPair X Y)
  have n : (A Z).map t.hom ≫ (J (inputPair (Y ⊗ X)) Z).hom =
      (J P Z).hom ≫ (((dualTensor X Y).hom ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X)) :=
    external_natural b hb be hbe (X := P) (X' := inputPair (Y ⊗ X))
      (dualTensor X Y).hom (𝟙 (Y ⊗ X)) (𝟙 Z)
  have a := external_associativity b hb hs be hbe he (inputPair X) (inputPair Y) Z
  have e := congrArg (fun f => f ≫ contract X (contract Y k)) a.symm
  simp only [Category.assoc] at e
  rw [show wrap b hb be hbe Y k = (J (inputPair Y) Z).hom ≫ contract Y k from rfl,
    ← wrap_comp b hb be hbe he X,wrap,inputTensor,Iso.trans_hom,Functor.map_comp,Category.assoc,
    wrap]
  erw [e,contract_tensor]
  erw [← Category.assoc ((A Z).map t.hom),n,Category.assoc]

end LeanK6.Divisibility.DiagonalAction
end
