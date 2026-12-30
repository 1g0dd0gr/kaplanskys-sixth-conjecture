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

public import LeanK6.InvariantTensors.InvariantProjection.PolynomialPairing

/-! # Adjoint linear substitutions for the Fischer pairing -/

@[expose] public section
noncomputable section
namespace LeanK6.InvariantProjection
open MvPolynomial
variable {S R : Type*} [Fintype S] [CommRing R]

def subst (A : Matrix S S R) : MvPolynomial S R →ₐ[R] MvPolynomial S R :=
  aeval fun i => ∑ j, C (A i j) * X j

@[simp] theorem subst_X (A : Matrix S S R) (i : S) :
    subst A (X i) = ∑ j, C (A i j) * X j := by simp [subst]

@[simp] theorem subst_C (A : Matrix S S R) (r : R) :
    subst A (C r) = C r := by simp [subst]

@[simp] theorem constantCoeff_subst (A : Matrix S S R) (P : MvPolynomial S R) :
    constantCoeff (subst A P) = constantCoeff P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp

theorem pderiv_subst (A : Matrix S S R) (P : MvPolynomial S R) (i : S) :
    pderiv i (subst A P) = ∑ j, C (A j i) * subst A (pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    have hk : pderiv i (subst A (X k)) = C (A k i) := by
      simp [map_sum, pderiv_X, Pi.single_apply, mul_ite]
    rw [map_mul, pderiv_mul, hp, hk]
    simp only [pderiv_mul, map_add, map_mul, pderiv_X, Pi.single_apply, apply_ite (subst A),
      map_zero, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul, mul_assoc]
    congr 1
    exact mul_comm _ _

/-- Right multiplication of a matrix of variables is adjoint to right
multiplication by the transpose. -/
theorem pair_subst (A : Matrix S S R) (P Q : MvPolynomial S R) :
    pair (subst A P) Q = pair P (subst A.transpose Q) := by
  induction P using MvPolynomial.induction_on generalizing Q with
  | C r => simp [pair_C]
  | add p q hp hq => rw [map_add, pair_add, hp, hq, pair_add]
  | mul_X p i hp =>
    rw [map_mul, subst_X, Finset.mul_sum, pair_sum, pair_mul_X, pderiv_subst, pair_sum_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, pair_C_mul, pair_mul_X, hp, pair_C_mul_right, Matrix.transpose_apply]

end LeanK6.InvariantProjection

