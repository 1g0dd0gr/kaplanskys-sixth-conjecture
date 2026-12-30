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
public import LeanK6.Divisibility.DiagonalAction.ActionRepresent
public import LeanK6.Divisibility.DiagonalAction.ActionSummands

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

open LeanK6.TraceBounds.Diagonal
open LeanK6.TraceBounds.Plank.SurfaceSummands
variable {n : ℕ} {d : Fin n → ℕ} (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
  (be : Basis (BlockIx d × BlockIx d) K E) (hbe : Fits be (times (matrixTable d) (matrixTable d)))
  (he : read be = grid (read b) (cop (read b))) [hd : ∀ i, NeZero (d i)]
local notation "B₀" => diagonal b hb be hbe
local notation "e₀" => sumBasis b hb hs be hbe
local notation "F" => act b hb be hbe
local notation "U₀" => fixed b hb be hbe he (𝟙_ 𝓒)
local notation "k₀" => Basis.singleton Unit K

open ProductCenter RepBlocks
open CategoryTheory.Limits

def dualRep (X : 𝓒) : 𝓒 := ⟨X.V,Rep.dual X.ρ⟩

def rightEval (hs : Function.Involutive (HopfAlgebra.antipode K (A := H))) (X : 𝓒) :
    X ⊗ dualRep X ⟶ 𝟙_ 𝓒 :=
  RepCat.ofMat (Rep.down K X.V) (Rep.cap X.ρ hs)

def leftEval (X : 𝓒) : dualRep X ⊗ X ⟶ 𝟙_ 𝓒 :=
  RepCat.ofMat (Rep.down K X.V) (Rep.capLeft X.ρ)

def removeOne (P : ProductCenter.Pair K 𝓒) :
    F ((ordinary b hb be hbe).obj P) (𝟙_ 𝓒) ≅ P.left ⊗ P.right :=
  (externalComparison b hb be hbe he (𝟙_ 𝓒)).app (P.left,MonoidalOpposite.mop P.right) ≪≫
    (tensorRight P.right).mapIso (ρ_ P.left)

omit hd in
theorem removeOne_mat (P : ProductCenter.Pair K 𝓒) :
    RepCat.mat (removeOne b hb be hbe he P).hom =
      Rep.shift K (Equiv.prodPUnit (P.left.V × P.right.V)) := by
  change (Rep.shift K (Equiv.prodPUnit P.left.V) ⊗ₖ (1 : Matrix P.right.V P.right.V K)) *
    Rep.shift K (middle P.left.V P.right.V Unit) = _
  rw [← RepCat.shift_refl,RepCat.shift_kron,RepCat.shift_mul_shift]
  rfl

local notation "Bᵢ" => summand b hb be hbe
local notation "eᵢ" => summandBasis b hb be hbe
local notation "β" => diagonalBeta b hb hs be hbe he

def termEval (i : Fin n) : (U₀).obj (Bᵢ i) ⟶ 𝟙_ 𝓒 :=
  (removeOne b hb be hbe he (simplePair b hb i)).hom ≫ rightEval hs (standard b hb i)

omit hd in
theorem termEval_mat (i : Fin n) :
    RepCat.mat (termEval b hb hs be hbe he i) =
      Rep.down K (Fin (d i)) * Rep.shift K (Equiv.prodPUnit (Fin (d i) × Fin (d i))) := by
  rw [termEval,RepCat.mat_comp,removeOne_mat]
  rfl

omit hd in
theorem termEval_value (i : Fin n) :
    Matrix.toLin (withUnit (X := term K d i) (eᵢ i)) k₀
      (RepCat.mat (termEval b hb hs be hbe he i)) = contractRight K (J K d i) := by
  apply (LinearMap.toMatrix (withUnit (X := term K d i) (eᵢ i)) k₀).injective
  rw [LinearMap.toMatrix_toLin,termEval_mat]
  ext ⟨⟩ ⟨⟨x,y⟩,⟨⟩⟩
  rw [Rep.mul_shift,LinearMap.toMatrix_apply,Basis.singleton_repr]
  change (1 : Matrix (Fin (d i)) (Fin (d i)) K) x y =
    contractRight K (J K d i) (withUnit (X := term K d i) (eᵢ i) ((x,y),()))
  rw [withUnit,Basis.reindex_apply]
  change (1 : Matrix (Fin (d i)) (Fin (d i)) K) x y =
    contractRight K (J K d i) (termBasis K d i (x,y))
  rw [termBasis,Basis.tensorProduct_apply]
  change _ = (Pi.basisFun K (Fin (d i))).dualBasis y (Pi.basisFun K (Fin (d i)) x)
  simp [Matrix.one_apply,Pi.single_apply,eq_comm]

theorem beta_on_inclusion (i : Fin n) :
    (U₀).map (inclusion b hb hs be hbe i) ≫ β = termEval b hb hs be hbe he i := by
  apply RepCat.hom_ext
  let e := withUnit (X := term K d i) (eᵢ i)
  let s := withUnit (X := diagSum K d) e₀
  apply (Matrix.toLin e k₀).injective
  rw [RepCat.mat_comp,Matrix.toLin_mul e s k₀]
  have h' := termEval_value b hb hs be hbe he i
  have q := withUnit_toLin (V := (Bᵢ i).V) (W := (B₀).V)
    (X := term K d i) (Y := diagSum K d) (eᵢ i) e₀
      (LinearMap.toMatrix (eᵢ i) e₀ (inclTerm K d i))
  rw [Matrix.toLin_toMatrix] at q
  refine Eq.trans ?_ h'.symm
  change (Matrix.toLin s k₀ (RepCat.mat β)).comp
    (Matrix.toLin e s (LinearMap.toMatrix (eᵢ i) e₀ (inclTerm K d i) ⊗ₖ
      (1 : Matrix Unit Unit K))) = contractRight K (J K d i)
  rw [q]
  exact TensorProduct.ext' (beta_right_evaluation b hb hs be hbe he i)

theorem beta_sum_right :
    β = ∑ i, (U₀).map (projection b hb hs be hbe i) ≫ termEval b hb hs be hbe he i := by
  have total : ∑ i, projection b hb hs be hbe i ≫ inclusion b hb hs be hbe i = 𝟙 (B₀) :=
    IsBilimit.total (isBiproduct b hb hs be hbe)
  calc
    β = (U₀).map (𝟙 (B₀)) ≫ β := by rw [(U₀).map_id,Category.id_comp]
    _ = _ := by
      rw [← total,Functor.map_sum,Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Functor.map_comp,Category.assoc,beta_on_inclusion]

end LeanK6.Divisibility.DiagonalAction
end
