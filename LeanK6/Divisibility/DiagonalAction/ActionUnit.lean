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
public import LeanK6.Divisibility.DiagonalAction.ActionDelta
public import LeanK6.Divisibility.DiagonalAction.ActionUnderlying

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
set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

variable {K H E : Type} [Field K] [Ring H] [HopfAlgebra K H] [Ring E] [HopfAlgebra K E]

local notation "𝓒" => RepCat K H
local notation "𝓔" => RepCat K E

open ProductCenter MonoidalOpposite
variable {n : ℕ} {d : Fin n → ℕ} (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
  (be : Basis (BlockIx d × BlockIx d) K E) (hbe : Fits be (times (matrixTable d) (matrixTable d)))
  (he : read be = grid (read b) (cop (read b))) [hd : ∀ i, NeZero (d i)]
local notation "U" => fixed b hb be hbe he (𝟙_ 𝓒)
local notation "O" => ordinary b hb be hbe
local notation "J" => ProductCenter.pairing K 𝓒 ⋙ O
local notation "Δ" => restrictDelta b hb be hbe
local notation "M" => underlying K H

def unitComparison : Δ ≅ U :=
  (extends_uniquely b hb be hbe he (𝟙_ 𝓒) (Δ)
    (restrictedComparison b hb be hbe)).exists.choose

theorem unitComparison_pure (X : 𝓒 × 𝓒ᴹᵒᵖ) :
    RepCat.mat ((unitComparison b hb be hbe he).hom.app ((J).obj X)) =
      Rep.shift K (Equiv.prodPUnit ((J).obj X).V).symm := by
  have e := (extends_uniquely b hb be hbe he (𝟙_ 𝓒) (Δ)
    (restrictedComparison b hb be hbe)).exists.choose_spec X
  rw [unitComparison,e,RepCat.mat_comp]
  let A := (ProductCenter.pairing K 𝓒).obj X
  change Rep.shift K (middle A.left.V A.right.V Unit).symm *
    RepCat.mat (restrictPairIso b hb be hbe A).hom = _
  rw [restrictPairIso_mat,← RepCat.shift_refl,RepCat.shift_kron,RepCat.shift_mul_shift]
  rfl

omit hd in
theorem insertion_natural {R S : 𝓔} (f : R ⟶ S) :
    (Δ ⋙ M).map f ≫ (forgetUnit K S.V).inv =
      (forgetUnit K R.V).inv ≫ (U ⋙ M).map f := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp,ModuleCat.hom_comp,Functor.comp_map,Functor.comp_map,
    underlying_map,underlying_map,restrict_map,fixed_map]
  change Matrix.mulVecLin (Rep.shift K (Equiv.prodPUnit S.V).symm) ∘ₗ
      Matrix.mulVecLin (RepCat.mat f) =
    Matrix.mulVecLin (RepCat.mat f ⊗ₖ (1 : Matrix Unit Unit K)) ∘ₗ
      Matrix.mulVecLin (Rep.shift K (Equiv.prodPUnit R.V).symm)
  rw [← Matrix.mulVecLin_mul,← Matrix.mulVecLin_mul]
  congr 1
  ext ⟨i,⟨⟩⟩ j
  rw [Rep.shift_mul,Rep.mul_shift]
  change RepCat.mat f i j = RepCat.mat f i j * (1 : Matrix Unit Unit K) () ()
  rw [Matrix.one_apply_eq,mul_one]

def insertUnit : Δ ⋙ M ≅ U ⋙ M :=
  NatIso.ofComponents (fun R => (forgetUnit K R.V).symm)
    (fun {_ _} f => insertion_natural b hb be hbe he f)

theorem unitComparison_underlying :
    Functor.isoWhiskerRight (unitComparison b hb be hbe he) M =
      insertUnit b hb be hbe he := by
  let c := Functor.isoWhiskerRight (unitComparison b hb be hbe he) M
  let a := insertUnit b hb be hbe he
  let t := Functor.isoWhiskerLeft (J) a
  refine (ordinaryExtension_unique b hb be hbe _ _ t c ?_).trans
    (ordinaryExtension_unique b hb be hbe _ _ t a (fun _ => rfl)).symm
  intro X
  apply ModuleCat.hom_ext
  change ((underlying K H).map ((unitComparison b hb be hbe he).hom.app ((J).obj X))).hom =
    Matrix.mulVecLin (Rep.shift K (Equiv.prodPUnit ((J).obj X).V).symm)
  rw [underlying_map,unitComparison_pure]
  rfl

theorem unitComparison_mat (R : 𝓔) :
    RepCat.mat ((unitComparison b hb be hbe he).hom.app R) =
      Rep.shift K (Equiv.prodPUnit R.V).symm := by
  apply Matrix.mulVecLin_injective
  exact congrArg ModuleCat.Hom.hom (NatTrans.congr_app
    (congrArg Iso.hom (unitComparison_underlying b hb be hbe he)) R)

include he in
theorem unit_action (R : 𝓔) (x : H) :
    (act b hb be hbe R (𝟙_ 𝓒)).ρ x =
      ((Δ).obj R).ρ x ⊗ₖ (1 : Matrix Unit Unit K) := by
  have h := RepCat.maps ((unitComparison b hb be hbe he).hom.app R) x
  rw [unitComparison_mat] at h
  ext ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
  have e := congrFun (congrFun h (i,())) j
  rw [Rep.mul_shift,Rep.shift_mul] at e
  change _ = ((Δ).obj R).ρ x i j * (1 : Matrix Unit Unit K) () ()
  rw [Matrix.one_apply_eq,mul_one]
  exact e

end LeanK6.Divisibility.DiagonalAction
end
