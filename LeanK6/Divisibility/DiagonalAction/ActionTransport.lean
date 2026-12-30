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
public import LeanK6.Divisibility.DiagonalAction.ActionResolution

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
open LeanK6.TraceBounds.Diagonal
open LeanK6.TraceBounds.Plank.SurfaceSummands
variable {n : ℕ} {d : Fin n → ℕ} (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
  (be : Basis (BlockIx d × BlockIx d) K E) (hbe : Fits be (times (matrixTable d) (matrixTable d)))
  (he : read be = grid (read b) (cop (read b))) [hd : ∀ i, NeZero (d i)]
local notation "B₀" => diagonal b hb be hbe

open ProductCenter
open scoped Matrix

local notation "X₀" => input b hb be hbe
local notation "L₀" => operator b hb hs be hbe he

variable {X Y : RepCat K H}

omit hd in
theorem split_inverse (f : X ≅ Y) :
    externalSplit b hb be hbe f.inv f.hom ≫ externalSplit b hb be hbe f.hom f.inv =
      𝟙 (X₀ X) := by
  apply RepCat.hom_ext
  rw [RepCat.mat_comp,split_matrix,split_matrix,← Matrix.mul_kronecker_mul,
    ← Matrix.transpose_mul,← RepCat.mat_comp, f.hom_inv_id,RepCat.mat_id,Matrix.transpose_one,
    RepCat.mat_id]
  exact Matrix.one_kronecker_one

def inputIso (f : X ≅ Y) : X₀ X ≅ X₀ Y where
  hom := externalSplit b hb be hbe f.inv f.hom
  inv := externalSplit b hb be hbe f.hom f.inv
  hom_inv_id := split_inverse b hb be hbe f
  inv_hom_id := split_inverse b hb be hbe f.symm

theorem operator_transport (f : X ≅ Y) : L₀ X = (inputIso b hb be hbe f).hom ▷ B₀ ≫ L₀ Y := by
  have h := resolution b hb hs be hbe he (I := Unit) (Z := fun _ => Y)
    (fun _ => f.inv) (fun _ => f.hom) (by rw [Fintype.sum_unique,f.hom_inv_id])
  rw [Fintype.sum_unique] at h
  exact h

variable {Z : RepCat K H}

def pairTransport (f : Y ⊗ X ≅ Z) :
    X₀ X ⊗ X₀ Y ≅ X₀ Z :=
  inputTensor b hb hs be hbe he X Y ≪≫ inputIso b hb be hbe f

theorem operator_pair (f : Y ⊗ X ≅ Z) :
    X₀ X ◁ L₀ Y ≫ L₀ X =
      (α_ (X₀ X) (X₀ Y) (B₀)).inv ≫ (pairTransport b hb hs be hbe he f).hom ▷ B₀ ≫ L₀ Z := by
  rw [operator_tensor,operator_transport b hb hs be hbe he f]
  change ((α_ (X₀ X) (X₀ Y) (B₀)).inv ≫ (inputTensor b hb hs be hbe he X Y).hom ▷ (B₀)) ≫ _ =
    _ ≫ ((inputTensor b hb hs be hbe he X Y).hom ≫ (inputIso b hb be hbe f).hom) ▷ B₀ ≫ _
  rw [Category.assoc,comp_whiskerRight,Category.assoc]

section Coherence
variable {C : Type*} [Category C] [MonoidalCategory C]
  {X' Y' Z' B R A W : C} (e : R ⟶ X') (r : A ⟶ Y' ⊗ W) (q : W ⟶ B)
  (u : Y' ⊗ B ⟶ B) (v : X' ⊗ B ⟶ B) (f : X' ⊗ Y' ⟶ Z') (w : Z' ⊗ B ⟶ B)

theorem iteration_start :
    R ◁ q ≫ e ▷ B ≫ v = (e ⊗ₘ 𝟙 W) ≫ X' ◁ q ≫ v := by
  rw [whisker_exchange_assoc,tensorHom_id]

theorem iteration_step
    (h : X' ◁ u ≫ v = (α_ X' Y' B).inv ≫ f ▷ B ≫ w) :
    R ◁ (r ≫ Y' ◁ q ≫ u) ≫ e ▷ B ≫ v =
      (e ⊗ₘ r) ≫ (α_ X' Y' W).inv ≫ f ▷ W ≫ Z' ◁ q ≫ w := by
  rw [whisker_exchange_assoc,whiskerLeft_comp,Category.assoc,whiskerLeft_comp,
    Category.assoc,h,associator_inv_naturality_right_assoc,whisker_exchange_assoc,
    tensorHom_def,Category.assoc]
end Coherence

end LeanK6.Divisibility.DiagonalAction
end
