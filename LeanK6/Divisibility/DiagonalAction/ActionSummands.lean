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
public import LeanK6.Divisibility.DiagonalAction.ActionDiagonal
public import LeanK6.Divisibility.DiagonalAction.ActionPairs

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.DiagonalAction
open CategoryTheory MonoidalCategory Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.External LeanK6.TraceBounds.Plank
open LeanK6.Statements.Fusion LeanK6.IntegralTensors.RegularMeridian LeanK6.RegularTrace
open scoped Kronecker TensorProduct Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 220000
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
  [hd : ∀ i, NeZero (d i)]
local notation "B₀" => diagonal b hb be hbe
local notation "e₀" => sumBasis b hb hs be hbe
local notation "L" => first b hb be hbe
local notation "D" => last b hb be hbe

open ProductCenter RepBlocks
open CategoryTheory.Limits

def simplePair (i : Fin n) : ProductCenter.Pair K 𝓒 :=
  let X := standard b hb i
  ⟨X,⟨X.V,Rep.dual X.ρ⟩⟩

def summand (i : Fin n) : 𝓔 :=
  (ordinary b hb be hbe).obj (simplePair b hb i)

local notation "Bᵢ" => summand b hb be hbe

def summandBasis (i : Fin n) : Basis (Bᵢ i).V K (term K d i) := termBasis K d i

omit hd in
theorem summand_model (i : Fin n) :
    Models (X := term K d i) b hb be hbe (Bᵢ i) (summandBasis b hb be hbe i)
      (SurfaceSummands.pairAction b hb i i) := by
  intro a c
  have q := outer_factors b hb be hbe (simplePair b hb i)
  rw [← product]
  change LinearMap.toMatrix (termBasis K d i) (termBasis K d i)
      (SurfaceSummands.pairAction b hb i i a c) =
    L ((ordinary b hb be hbe).obj (simplePair b hb i)) a *
      D ((ordinary b hb be hbe).obj (simplePair b hb i)) c
  rw [q.1,q.2,SurfaceSummands.pairAction,termBasis,TensorProduct.toMatrix_map]
  let e := Pi.basisFun K (Fin (d i))
  let P := Block.actionHom b hb (Split.scalarUnit K d i)
  change LinearMap.toMatrix e e (chart e P a) ⊗ₖ
      LinearMap.toMatrix e.dualBasis e.dualBasis
        (chart e P (HopfAlgebra.antipode K c)).dualMap =
    (P a ⊗ₖ (1 : Matrix (Fin (d i)) (Fin (d i)) K)) *
      ((1 : Matrix (Fin (d i)) (Fin (d i)) K) ⊗ₖ (P (HopfAlgebra.antipode K c))ᵀ)
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,chart_matrix,
    LinearMap.dualMap_def,LinearMap.toMatrix_transpose,chart_matrix]

def inclusion (i : Fin n) : Bᵢ i ⟶ B₀ :=
  RepCat.ofMat (LinearMap.toMatrix (summandBasis b hb be hbe i) e₀ (inclTerm K d i))
    (((summand_model b hb be hbe i).hom (sum_model b hb hs be hbe) _).mpr
      (fun a c => (onSum_incl b hb i a c).symm))

def projection (i : Fin n) : B₀ ⟶ Bᵢ i :=
  RepCat.ofMat (LinearMap.toMatrix e₀ (summandBasis b hb be hbe i) (projTerm K d i))
    (((sum_model b hb hs be hbe).hom (summand_model b hb be hbe i) _).mpr
      (fun a c => proj_onSum b hb i a c))

def bicone : Bicone (Bᵢ) where
  pt := B₀
  ι := inclusion b hb hs be hbe
  π := projection b hb hs be hbe
  ι_π := by
    intro i j
    by_cases h : i = j
    · subst j
      rw [dite_eq_left rfl,eqToHom_refl]
      apply RepCat.hom_ext
      rw [RepCat.mat_comp,RepCat.mat_id,inclusion,projection,RepCat.mat_ofMat,RepCat.mat_ofMat,
        ← LinearMap.toMatrix_comp,← LinearMap.toMatrix_id (summandBasis b hb be hbe i)]
      congr 1
      apply LinearMap.ext
      intro x
      simp [projTerm,inclTerm]
    · rw [dite_eq_right h]
      apply RepCat.hom_ext
      rw [RepCat.mat_comp,RepCat.mat_zero,inclusion,projection,RepCat.mat_ofMat,RepCat.mat_ofMat,
        ← LinearMap.toMatrix_comp]
      have z : (projTerm K d j).comp (inclTerm K d i) = 0 := by
        apply LinearMap.ext
        intro x
        simp [projTerm,inclTerm,DirectSum.component.of,h]
      rw [z,map_zero]

def isBiproduct : (bicone b hb hs be hbe).IsBilimit := by
  apply isBilimitOfTotal
  apply RepCat.hom_ext
  rw [RepCat.mat_sum,RepCat.mat_id]
  have h : (∑ i : Fin n, (inclTerm K d i).comp (projTerm K d i)) = LinearMap.id := by
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply,LinearMap.sum_apply,Finset.sum_eq_single i]
    · simp [projTerm,inclTerm]
    · intro j _ h
      simp [projTerm,inclTerm,DirectSum.component.of,h.symm]
    · simp
  have q := congrArg (LinearMap.toMatrix e₀ e₀) h
  rw [map_sum,LinearMap.toMatrix_id] at q
  refine Eq.trans ?_ q
  apply Finset.sum_congr rfl
  intro i _
  rw [RepCat.mat_comp,LinearMap.toMatrix_comp e₀ (summandBasis b hb be hbe i) e₀]
  rfl

end LeanK6.Divisibility.DiagonalAction
end
