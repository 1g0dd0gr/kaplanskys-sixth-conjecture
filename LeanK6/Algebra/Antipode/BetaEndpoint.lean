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

public import LeanK6.Algebra.Antipode.Equivariance
public import LeanK6.Algebra.Antipode.BetaInsertion

public section

/-!
# The β insertion in the final matrix of §7.2
-/

noncomputable section
namespace LeanK6.TraceBounds.Diagonal

open Module Coalgebra HopfAlgebra TensorProduct LeanK6.GroundField
open LeanK6.LocalBridge LeanK6.TracePairing
open scoped Kronecker

variable {K H V I : Type*} [Field K] [Ring H] [HopfAlgebra K H] [AddCommGroup V]
    [Module K V] [Fintype I] [DecidableEq I]

local instance betaEndpointGroup : AddCommGroup (Word K V) := TensorProduct.addCommGroup

theorem wordInsert_expand (e : Basis I K V) (F : End K V) :
    wordInsert e F = ∑ j, ∑ i,
      (LinearMap.toMatrix e e F) i j • (e.coord j ⊗ₜ[K] e i) := by
  unfold wordInsert
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← e.sum_repr (F (e j))]
  simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, LinearMap.toMatrix_apply]

/-- Expanding both coevaluations in the same basis gives the trace against F ⊠ G in the
order determined by the bend. -/
theorem concrete_trace_insertion (ρ : H →ₐ[K] End K V) (e : Basis I K V)
    (F G : End K V) :
    Matrix.trace (((LinearMap.toMatrix e e F) ⊗ₖ (LinearMap.toMatrix e e G)) * concrete ρ e)
      = tested ρ (wordInsert e F) (wordInsert e G) := by
  let A := LinearMap.toMatrix e e F
  let B := LinearMap.toMatrix e e G
  let left (t : Word K V) : Word K V →ₗ[K] K :=
    (firstFunctional (wordAction ρ) t).comp swapPair
  let right (z : Word K V) : Word K V →ₗ[K] K :=
    secondFunctional (wordAction ρ) (swapPair z)
  have ll (z t : Word K V) : left t z = tested ρ z t := rfl
  have rr (z t : Word K V) : right z t = tested ρ z t := rfl
  have expandLeft (t : Word K V) : tested ρ (wordInsert e F) t =
      ∑ j, ∑ i, A i j * tested ρ (e.coord j ⊗ₜ[K] e i) t := by
    conv_lhs => rw [← ll, wordInsert_expand]
    simp only [map_sum,map_smul,smul_eq_mul]
    simp only [ll,A]
  have expandRight (z : Word K V) : tested ρ z (wordInsert e G) =
      ∑ l, ∑ k, B k l * tested ρ z (e.coord l ⊗ₜ[K] e k) := by
    conv_lhs => rw [← rr, wordInsert_expand]
    simp only [map_sum,map_smul,smul_eq_mul]
    simp only [rr,B]
  rw [expandLeft]
  simp only [expandRight, Finset.mul_sum, ← mul_assoc]
  change Matrix.trace ((A ⊗ₖ B) * concrete ρ e) = _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, concrete, Matrix.of_apply]
  have middle : (∑ i, ∑ k, ∑ j, ∑ l,
      A i j * B k l * tested ρ (e.coord j ⊗ₜ[K] e i) (e.coord l ⊗ₜ[K] e k)) =
      ∑ i, ∑ j, ∑ k, ∑ l,
      A i j * B k l * tested ρ (e.coord j ⊗ₜ[K] e i) (e.coord l ⊗ₜ[K] e k) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [middle, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_comm

theorem concrete_trace_of_beta_ext (hβ : BetaExt K H)
    (ρ : H →ₐ[K] End K V) (e : Basis I K V)
    (hs : Function.Involutive (antipode K (A := H))) (F G : End K V)
    (hF : ∀ h, F * ρ h = ρ h * F) (hG : ∀ h, G * ρ h = ρ h * G) :
    Matrix.trace (((LinearMap.toMatrix e e F) ⊗ₖ (LinearMap.toMatrix e e G)) * concrete ρ e)
      = LinearMap.trace K V (F * G) * LinearMap.trace K (Dual K H) (1 : End K (Dual K H)) := by
  rw [concrete_trace_insertion, insertion_trace_of_beta_ext hβ e ρ hs F G hF hG]

theorem concrete_trace_via_beta (ρ : H →ₐ[K] End K V) (e : Basis I K V)
    (hs : Function.Involutive (antipode K (A := H))) (F G : End K V)
    (hF : ∀ h, F * ρ h = ρ h * F) (hG : ∀ h, G * ρ h = ρ h * G) :
    Matrix.trace (((LinearMap.toMatrix e e F) ⊗ₖ (LinearMap.toMatrix e e G)) * concrete ρ e)
      = LinearMap.trace K V (F * G) * LinearMap.trace K (Dual K H) (1 : End K (Dual K H)) :=
  concrete_trace_of_beta_ext betaExt_open_close ρ e hs F G hF hG

end LeanK6.TraceBounds.Diagonal

noncomputable section
namespace LeanK6.TraceBounds.Diagonal
open Module Coalgebra HopfAlgebra LeanK6.GroundField LeanK6.LocalBridge LeanK6.TracePairing
open scoped Kronecker

variable {K H : Type*} [Field K] [Ring H] [HopfAlgebra K H]
  {n : ℕ} {d m : Fin n → ℕ}

/-- The computed form applies to the original split table and the same
bent diagonal map on the repeated simple blocks. -/
theorem amplified_trace_of_beta_ext (hβ : BetaExt K H)
    (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
    (hs : Function.Involutive (antipode K (A := H)))
    (f g : Blocks (SimpleCoord m) K) :
    Matrix.trace (((amplify (SimpleCoord d) f) ⊗ₖ (amplify (SimpleCoord d) g)) *
        bent (diagonal m (table b))) =
      (Fintype.card (BlockIx d) : K) *
        Matrix.trace ((amplify (SimpleCoord d) f) * (amplify (SimpleCoord d) g)) := by
  let e := Pi.basisFun K (Coord d m)
  let Fm := LinearMap.toMatrixAlgEquiv e
  let ρ := Fm.symm.toAlgHom.comp (rhoAlg b hb m)
  let S (a : Blocks (SimpleCoord m) K) := Fm.symm (amplify (SimpleCoord d) a)
  have hρ (a : BlockIx d) : LinearMap.toMatrix e e (ρ (b a)) = rho K m a := by
    change Fm (Fm.symm ((b.constr K (rho K m)) (b a))) = _
    rw [AlgEquiv.apply_symm_apply, Basis.constr_basis]
  have hS (a : Blocks (SimpleCoord m) K) :
      LinearMap.toMatrix e e (S a) = amplify (SimpleCoord d) a := Fm.apply_symm_apply _
  have commute (a : Blocks (SimpleCoord m) K) (h : H) : S a * ρ h = ρ h * S a := by
    let L := (LinearMap.mulLeft K (S a)).comp ρ.toLinearMap
    let R := (LinearMap.mulRight K (S a)).comp ρ.toLinearMap
    change L h = R h
    refine DFunLike.congr_fun (b.ext fun v => ?_) h
    change S a * ρ (b v) = ρ (b v) * S a
    apply Fm.injective
    rw [map_mul,map_mul]
    change LinearMap.toMatrix e e (S a) * LinearMap.toMatrix e e (ρ (b v)) =
      LinearMap.toMatrix e e (ρ (b v)) * LinearMap.toMatrix e e (S a)
    rw [hρ,hS]
    exact (rho_commute m v a).symm
  have q := concrete_trace_of_beta_ext hβ ρ e hs (S f) (S g) (commute f) (commute g)
  have hdim : LinearMap.trace K (Dual K H) (1 : End K (Dual K H)) =
      (Fintype.card (BlockIx d) : K) := by
    rw [LinearMap.trace_eq_matrix_trace K b.dualBasis, LinearMap.toMatrix_one, Matrix.trace_one]
  rw [bent_eq ρ b e hρ]
  rw [hS, hS, hdim, LinearMap.trace_eq_matrix_trace K e] at q
  simpa only [LinearMap.toMatrix_mul, hS, mul_comm] using q

theorem amplified_trace_via_beta (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
    (hs : Function.Involutive (antipode K (A := H)))
    (f g : Blocks (SimpleCoord m) K) :
    Matrix.trace (((amplify (SimpleCoord d) f) ⊗ₖ (amplify (SimpleCoord d) g)) *
        bent (diagonal m (table b))) =
      (Fintype.card (BlockIx d) : K) *
        Matrix.trace ((amplify (SimpleCoord d) f) * (amplify (SimpleCoord d) g)) :=
  amplified_trace_of_beta_ext betaExt_open_close b hb hs f g

theorem table_trace_via_beta (x : Slot (BlockIx d) → K) (hx : Valid (matrixTable d) x)
    (hs : InvolutiveTable x) (f g : Blocks (SimpleCoord m) K) :
    Matrix.trace (((amplify (SimpleCoord d) f) ⊗ₖ (amplify (SimpleCoord d) g)) *
        bent (diagonal m x)) =
      (Fintype.card (BlockIx d) : K) *
        Matrix.trace ((amplify (SimpleCoord d) f) * (amplify (SimpleCoord d) g)) := by
  let e : SplitAlg K d ≃ₐ[K] SplitAlg K d := AlgEquiv.refl
  let b := splitBasis e
  have hfit : Fits b (matrixTable d) := split_fits e
  let := hopfOfTable b (matrixTable d) x hfit hx
  have hb : table b = x := coordinates_hopfOfTable b (matrixTable d) x hfit hx
  rw [← hb] at hs ⊢
  exact amplified_trace_via_beta b hfit (involutive_of_table b hs) f g

end LeanK6.TraceBounds.Diagonal
