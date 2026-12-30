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
public import LeanK6.Divisibility.DiagonalAction.ActionForm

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
local notation "β" => diagonalBeta b hb hs be hbe he
local notation "τ" => target b hb hs be hbe he

variable (X Y : RepCat K H)

local notation "W" => wrap b hb be hbe
local notation "α₀" => assocIso b hb be hbe he

theorem target_wrap :
    τ X = (α₀ (X₀ X) B₀ (𝟙_ 𝓒)).hom ≫ W X β := by
  rw [target,evaluation_eq]
  rfl

def packInput :
    X₀ X ⊗ (X₀ Y ⊗ B₀) ≅ X₀ (Y ⊗ X) ⊗ B₀ :=
  (α_ (X₀ X) (X₀ Y) (B₀)).symm ≪≫
    (tensorRight (B₀)).mapIso (inputTensor b hb hs be hbe he X Y)

theorem target_nested :
    (U₀).map (α_ (X₀ X) (X₀ Y) (B₀)).hom ≫ (U₀).map (X₀ X ◁ L₀ Y) ≫ τ X =
      (α₀ (X₀ X ⊗ X₀ Y) (B₀) (𝟙_ 𝓒)).hom ≫
      (α₀ (X₀ X) (X₀ Y) ((U₀).obj (B₀))).hom ≫ W X (W Y β) := by
  rw [target_wrap,← Category.assoc ((U₀).map (X₀ X ◁ L₀ Y)),assoc_right,
    Category.assoc,wrap_comp,operator_equation,target_wrap,← wrap_comp b hb be hbe he X]
  have a := assoc_three b hb be hbe he (X₀ X) (X₀ Y) (B₀) (𝟙_ 𝓒)
  have q := congrArg (fun f => f ≫ W X (W Y β)) a
  simp only [Category.assoc] at q
  exact q

theorem target_packed :
    (U₀).map (α_ (X₀ X) (X₀ Y) (B₀)).hom ≫
      (U₀).map (packInput b hb hs be hbe he X Y).hom ≫ τ (Y ⊗ X) =
      (α₀ (X₀ X ⊗ X₀ Y) (B₀) (𝟙_ 𝓒)).hom ≫
      (α₀ (X₀ X) (X₀ Y) ((U₀).obj (B₀))).hom ≫ W X (W Y β) := by
  rw [← Category.assoc,← Functor.map_comp,packInput,Iso.trans_hom,Iso.symm_hom,
    Iso.hom_inv_id_assoc,Functor.mapIso_hom,target_wrap,← Category.assoc]
  erw [assoc_left b hb be hbe he (inputTensor b hb hs be hbe he X Y).hom]
  rw [Category.assoc]
  erw [wrap_tensor b hb hs be hbe he X Y β]
  rfl

theorem operator_tensor :
    X₀ X ◁ L₀ Y ≫ L₀ X =
      (packInput b hb hs be hbe he X Y).hom ≫ L₀ (Y ⊗ X) := by
  apply (represent b hb hs be hbe he _).injective
  rw [represent_natural,represent_natural,represent_apply,represent_apply,
    operator_equation,operator_equation]
  apply (cancel_epi ((U₀).map (α_ (X₀ X) (X₀ Y) (B₀)).hom)).mp
  rw [target_nested,target_packed]

end LeanK6.Divisibility.DiagonalAction
end
