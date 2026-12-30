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

public import LeanK6.Divisibility.DiagonalObject.SurfaceSummands
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Contraction

@[expose] public section
noncomputable section
namespace LeanK6.TraceBounds.Plank.SurfaceSummands
open Module Matrix HopfAlgebra
open LeanK6.GroundField LeanK6.Power.Half LeanK6.TraceBounds.Diagonal
open scoped Matrix TensorProduct DirectSum

variable {K H : Type} [Field K] [Ring H] [HopfAlgebra K H]
variable {n : ℕ} {d : Fin n → ℕ}
abbrev J (K : Type) (d : Fin n → ℕ) (i : Fin n) := Fin (d i) → K
abbrev term (K : Type) [Field K] (d : Fin n → ℕ) (i : Fin n) :=
  J K d i ⊗[K] Dual K (J K d i)
abbrev diagSum (K : Type) [Field K] (d : Fin n → ℕ) := ⨁ i : Fin n, term K d i

def termBasis (K : Type) [Field K] (d : Fin n → ℕ) (i : Fin n) :
    Basis (Fin (d i) × Fin (d i)) K (term K d i) :=
  (Pi.basisFun K (Fin (d i))).tensorProduct (Pi.basisFun K (Fin (d i))).dualBasis

def coordinates (K : Type) [Field K] (d : Fin n → ℕ) :
    diagSum K d ≃ₗ[K] (BlockIx d → K) :=
  (DirectSum.linearEquivFunOnFintype K _ (term K d)).trans
    ((LinearEquiv.piCongrRight (fun i => (termBasis K d i).equivFun)).trans
      (LinearEquiv.piCurry K (fun (i : Fin n) (_ : Fin (d i) × Fin (d i)) => K)).symm)

variable (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
variable (hs : Function.Involutive (antipode K (A := H)))

def sumIso : diagSum K d ≃ₗ[K] Dual K H := (coordinates K d).trans (phi b hs)

theorem coordinates_pure (i : Fin n) (v : J K d i) (η : Dual K (J K d i)) :
    coordinates K d (DirectSum.lof K _ (term K d) i (v ⊗ₜ[K] η)) = cell b hb i v η := by
  funext ⟨j,r,s⟩
  change (termBasis K d j).equivFun ((DirectSum.linearEquivFunOnFintype K _ (term K d))
    (DirectSum.lof K _ (term K d) i (v ⊗ₜ[K] η)) j) (r,s) = _
  rw [DirectSum.linearEquivFunOnFintype_lof]
  by_cases eq : j = i
  · subst j
    rw [Pi.single_eq_same,cell_at]
    simp [termBasis,Basis.equivFun_apply,Pi.basisFun_apply,mul_comm]
  · rw [Pi.single_eq_of_ne eq, map_zero,cell_off b hb i j eq]; rfl

theorem sumIso_pure (i : Fin n) (v : J K d i) (η : Dual K (J K d i)) :
    sumIso b hs (DirectSum.lof K _ (term K d) i (v ⊗ₜ[K] η)) =
      phi b hs (cell b hb i v η) := by
  exact congrArg (phi b hs) (coordinates_pure b hb i v η)

def onSum (a c : H) : diagSum K d →ₗ[K] diagSum K d :=
  DirectSum.toModule K _ _ (fun i => (DirectSum.lof K _ (term K d) i).comp
    (TensorProduct.map (rep b hb i a) (dualAction K H (rep b hb i) c)))

theorem sum_equivariant (a c : H) :
    ((leftAction K H a).comp (rightAction K H c)).comp (sumIso b hs).toLinearMap =
      (sumIso b hs).toLinearMap.comp (onSum b hb a c) := by
  apply DirectSum.linearMap_ext
  intro i
  apply TensorProduct.ext'
  intro v η
  change leftAction K H a (rightAction K H c (sumIso b hs
    (DirectSum.lof K _ (term K d) i (v ⊗ₜ[K] η)))) =
      sumIso b hs (onSum b hb a c (DirectSum.lof K _ (term K d) i (v ⊗ₜ[K] η)))
  rw [sumIso_pure b hb hs,right_cell,left_cell,onSum,DirectSum.toModule_lof,
    LinearMap.comp_apply,TensorProduct.map_tmul,sumIso_pure b hb hs]

include hb in
theorem beta_sum :
    (LinearMap.applyₗ (R := K) (1 : H)).comp (sumIso b hs).toLinearMap =
    DirectSum.toModule K _ K (fun i => contractRight K (J K d i)) := by
  apply DirectSum.linearMap_ext
  intro i
  apply TensorProduct.ext'
  intro v η
  change sumIso b hs (DirectSum.lof K _ (term K d) i (v ⊗ₜ[K] η)) 1 = _
  rw [sumIso_pure b hb hs,beta_cell]
  change η v = DirectSum.toModule K _ K (fun i => contractRight K (J K d i))
    (DirectSum.lof K _ (term K d) i (v ⊗ₜ[K] η))
  rw [DirectSum.toModule_lof]
  rfl


theorem native_sum_matrix (a c : BlockIx d) (y : diagSum K d) :
    (Plank.surface b hb).mat (a,c) *ᵥ b.dualBasis.equivFun (sumIso b hs y) =
    b.dualBasis.equivFun (sumIso b hs (onSum b hb (b a) (b c) y)) := by
  have chart (A : Module.End K (Dual K H)) (l : Dual K H) :
      LinearMap.toMatrix b.dualBasis b.dualBasis A *ᵥ b.dualBasis.equivFun l =
        b.dualBasis.equivFun (A l) := by
    ext k
    exact congrFun (LinearMap.toMatrix_mulVec_repr b.dualBasis b.dualBasis A l) k
  rw [Plank.surface_mat,← Matrix.mulVec_mulVec]
  change LinearMap.toMatrix b.dualBasis b.dualBasis _ *ᵥ
    (LinearMap.toMatrix b.dualBasis b.dualBasis _ *ᵥ _) = _
  rw [chart,chart]
  exact congrArg b.dualBasis.equivFun
    (LinearMap.congr_fun (sum_equivariant b hb hs (b a) (b c)) y)

end LeanK6.TraceBounds.Plank.SurfaceSummands
end
