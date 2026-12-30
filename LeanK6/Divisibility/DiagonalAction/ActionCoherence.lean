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
public import LeanK6.Divisibility.DiagonalAction.ActionPairs
public import LeanK6.Divisibility.ProductCategories.RepMonoidalComparison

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
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

variable {K H E ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Ring E] [HopfAlgebra K E]
  [Fintype ι] [DecidableEq ι] {t : Table ι} (b : Basis ι K H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
  (be : Basis (ι × ι) K E) (hbe : Fits be (times t t))
  (he : read be = grid (read b) (cop (read b)))

local notation "𝓒" => RepCat K H
local notation "𝓔" => RepCat K E

open ProductCenter MonoidalOpposite
open CategoryTheory.Limits
local notation "F" => act b hb be hbe

local notation "O" => ordinary b hb be hbe
local notation "P" => ProductCenter.Pair K 𝓒

local notation "M" => Copposite.asCop b hb hs ⋙ Copposite.external b hb hs be hbe

def externalTensor (X Y : P) :
    (O).obj X ⊗ (O).obj Y ≅ (O).obj (X.reversed Y) := by
  letI := Copposite.externalMonoidal b hb hs be hbe he
  exact Functor.Monoidal.μIso (M) (X.left,mop X.right) (Y.left,mop Y.right)

def externalUnit : 𝟙_ 𝓔 ≅ (O).obj ProductCenter.Pair.one := by
  letI := Copposite.externalMonoidal b hb hs be hbe he
  exact Functor.Monoidal.εIso (M)

theorem externalTensor_hom (X Y : P) :
    (externalTensor b hb hs be hbe he X Y).hom =
      (plainTensorator b hb be hbe he X Y).hom :=
  Copposite.recovered_tensorator b hb hs be hbe he (X.left,mop X.right) (Y.left,mop Y.right)

theorem externalUnit_hom :
    (externalUnit b hb hs be hbe he).hom = (plainUnitor b hb be hbe he).hom :=
  Copposite.recovered_unitor b hb hs be hbe he

theorem externalTensor_mat (X Y : P) :
    RepCat.mat (externalTensor b hb hs be hbe he X Y).hom =
      Rep.shift K (arrangement X Y) := by
  rw [externalTensor_hom]
  exact plain_mat_μ b hb be hbe he X Y

theorem externalUnit_mat :
    RepCat.mat (externalUnit b hb hs be hbe he).hom = Rep.shift K unitPair.symm := by
  rw [externalUnit_hom]
  rfl

theorem externalIso_mat (X : P) (Z : 𝓒) :
    RepCat.mat (externalIso b hb be hbe X Z).hom =
      Rep.shift K (middle X.left.V X.right.V Z.V) := rfl

theorem assocIso_mat (R S : 𝓔) (Z : 𝓒) :
    RepCat.mat (assocIso b hb be hbe he R S Z).hom =
      Rep.shift K (Equiv.prodAssoc R.V S.V Z.V) := rfl

theorem unitIso_mat (Z : 𝓒) :
    RepCat.mat (unitIso b hb be hbe he Z).hom =
      Rep.shift K (Equiv.punitProd Z.V) := rfl

local notation "A" => fixed b hb be hbe he
local notation "B" => acting b hb be hbe he
local notation "J" => externalIso b hb be hbe

def pairAssoc (X Y : P) (Z : 𝓒) :
    ((X.left ⊗ Y.left) ⊗ Z) ⊗ (Y.right ⊗ X.right) ≅
      (X.left ⊗ ((Y.left ⊗ Z) ⊗ Y.right)) ⊗ X.right :=
  (α_ _ _ _).symm ≪≫
    (tensorRight X.right).mapIso
      ((tensorRight Y.right).mapIso (α_ X.left Y.left Z) ≪≫ α_ _ _ _)

theorem mat_tensorRight {X Y Z : 𝓒} (f : X ⟶ Y) :
    RepCat.mat ((tensorRight Z).map f) = RepCat.mat f ⊗ₖ (1 : Matrix Z.V Z.V K) := rfl

theorem external_associativity (X Y : P) (Z : 𝓒) :
    (A Z).map (externalTensor b hb hs be hbe he X Y).hom ≫
      (J (X.reversed Y) Z).hom ≫ (pairAssoc X Y Z).hom =
    (assocIso b hb be hbe he ((O).obj X) ((O).obj Y) Z).hom ≫
      (B ((O).obj X)).map (J Y Z).hom ≫ (J X ((Y.left ⊗ Z) ⊗ Y.right)).hom := by
  apply RepCat.hom_ext
  simp only [pairAssoc,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Functor.map_comp,
    RepCat.mat_comp,fixed_map,acting_map,externalTensor_mat,externalIso_mat,assocIso_mat,
    mat_tensorRight,RepCat.mat_assoc,RepCat.mat_assoc_inv,
    ← RepCat.shift_refl,RepCat.shift_kron,RepCat.shift_mul_shift]
  rfl

theorem external_unit (Z : 𝓒) :
    (A Z).map (externalUnit b hb hs be hbe he).hom ≫ (J ProductCenter.Pair.one Z).hom ≫
      (λ_ Z).hom ▷ (𝟙_ 𝓒) ≫ (ρ_ Z).hom = (unitIso b hb be hbe he Z).hom := by
  apply RepCat.hom_ext
  simp only [RepCat.mat_comp,fixed_map,externalUnit_mat,externalIso_mat,unitIso_mat,
    RepCat.mat_whiskerRight,RepCat.mat_left,RepCat.mat_right,← RepCat.shift_refl,
    RepCat.shift_kron,RepCat.shift_mul_shift]
  rfl

theorem acting_external (X : P) {Y Z : 𝓒} (g : Y ⟶ Z) :
    (B ((O).obj X)).map g ≫ (J X Z).hom =
      (J X Y).hom ≫ ((X.left ◁ g) ▷ X.right) := by
  have h := external_natural b hb be hbe (X := X) (X' := X) (𝟙 _) (𝟙 _) g
  have hid : (O).map ((𝟙 X.left) ⊗ₜ[K] (𝟙 X.right)) = 𝟙 ((O).obj X) := (O).map_id X
  rw [id_tensorHom,tensorHom_id,hid] at h
  exact h

local notation "α₀" => assocIso b hb be hbe he

theorem assoc_left {R R' : 𝓔} (f : R ⟶ R') (S : 𝓔) (Z : 𝓒) :
    (A Z).map (f ▷ S) ≫ (α₀ R' S Z).hom =
      (α₀ R S Z).hom ≫ (A (F S Z)).map f := by
  let := action b hb be hbe he
  have h := MonoidalLeftAction.actionAssocIso_hom_naturality f (𝟙 S) (𝟙 Z)
  rw [tensorHom_id,MonoidalLeftAction.actionHom_id (𝟙 S),
    MonoidalLeftAction.id_actionHomLeft] at h
  exact h

theorem assoc_right (R : 𝓔) {S S' : 𝓔} (g : S ⟶ S') (Z : 𝓒) :
    (A Z).map (R ◁ g) ≫ (α₀ R S' Z).hom =
      (α₀ R S Z).hom ≫ (B R).map ((A Z).map g) := by
  let := action b hb be hbe he
  have h := MonoidalLeftAction.actionAssocIso_hom_naturality (𝟙 R) g (𝟙 Z)
  rw [id_tensorHom] at h
  exact h

theorem assoc_three (R S T : 𝓔) (Z : 𝓒) :
    (A Z).map (α_ R S T).hom ≫ (α₀ R (S ⊗ T) Z).hom ≫ (B R).map (α₀ S T Z).hom =
      (α₀ (R ⊗ S) T Z).hom ≫ (α₀ R S (F T Z)).hom := by
  let := action b hb be hbe he
  exact MonoidalLeftAction.associator_actionHom R S T Z

theorem assoc_unit (R : 𝓔) (Z : 𝓒) :
    (A Z).map (λ_ R).hom =
      (α₀ (𝟙_ 𝓔) R Z).hom ≫ (unitIso b hb be hbe he (F R Z)).hom := by
  let := action b hb be hbe he
  exact MonoidalLeftAction.leftUnitor_actionHom R Z

end LeanK6.Divisibility.DiagonalAction
end
