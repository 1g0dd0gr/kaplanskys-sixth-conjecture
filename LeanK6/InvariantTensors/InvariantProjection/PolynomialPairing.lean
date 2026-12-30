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

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Ring

/-!
# The Fischer pairing

The pairing enters the scalar case of power-reductivity in §5.3. All constructions
here work over a commutative ring. Multiplication by a variable is adjoint to
differentiation in that variable.
-/
@[expose] public section

noncomputable section
namespace LeanK6.InvariantProjection
open MvPolynomial
variable {S R : Type*} [Fintype S] [CommRing R]

/-- The product of the factorials of the exponents. -/
def weight (m : S →₀ ℕ) : ℕ := ∏ i, (m i).factorial

theorem weight_succ (m : S →₀ ℕ) (i : S) :
    weight (m + Finsupp.single i 1) = (m i + 1) * weight m := by
  classical
  unfold weight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => (m j).factorial) (Finset.mem_univ i)]
  simp only [add_apply, Finsupp.single_eq_same, Nat.factorial_succ, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  simp [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1]

/-- Bilinear, with the monomials as an orthogonal basis. -/
def pair (P Q : MvPolynomial S R) : R :=
  P.coeff.sum fun m a => (weight m : R) * a * Q.coeff m

theorem pair_monomial (m : S →₀ ℕ) (r : R) (Q : MvPolynomial S R) :
    pair (monomial m r) Q = weight m * r * Q.coeff m :=
  MvPolynomial.sum_monomial_eq (by simp)

theorem pair_add (P T Q : MvPolynomial S R) :
    pair (P + T) Q = pair P Q + pair T Q := by
  classical
  unfold pair
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (by simp) (by intros; ring)

theorem pair_add_right (P Q T : MvPolynomial S R) :
    pair P (Q + T) = pair P Q + pair P T := by
  simp [pair, Finsupp.sum, mul_add, Finset.sum_add_distrib]

@[simp] theorem pair_zero (Q : MvPolynomial S R) : pair 0 Q = 0 := by simp [pair]

@[simp] theorem pair_zero_right (P : MvPolynomial S R) : pair P 0 = 0 := by simp [pair]

theorem pair_sum {α : Type*} (s : Finset α) (f : α → MvPolynomial S R) (Q : MvPolynomial S R) :
    pair (∑ i ∈ s, f i) Q = ∑ i ∈ s, pair (f i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, pair_add, ih, Finset.sum_insert hi]

theorem pair_sum_right {α : Type*} (s : Finset α) (f : α → MvPolynomial S R)
    (P : MvPolynomial S R) :
    pair P (∑ i ∈ s, f i) = ∑ i ∈ s, pair P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, pair_add_right, ih, Finset.sum_insert hi]

theorem pair_C (r : R) (Q : MvPolynomial S R) :
    pair (C r) Q = r * constantCoeff Q := by
  rw [C_apply, pair_monomial]
  simp [weight, constantCoeff_eq]

theorem pair_C_mul (r : R) (P Q : MvPolynomial S R) :
    pair (C r * P) Q = r * pair P Q := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, pair_add, pair_add, hp, hq, mul_add]
  | monomial m a => rw [C_mul_monomial, pair_monomial, pair_monomial]; ring

theorem pair_C_mul_right (r : R) (P Q : MvPolynomial S R) :
    pair P (C r * Q) = r * pair P Q := by
  simp only [pair, Finsupp.sum, coeff_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pair_mul_X (P Q : MvPolynomial S R) (i : S) :
    pair (P * X i) Q = pair P (pderiv i Q) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, pair_add, hp, hq, pair_add]
  | monomial m a =>
    rw [X, monomial_mul_monomial, pair_monomial, pair_monomial, coeff_pderiv, weight_succ]
    push_cast
    ring

theorem pair_X_mul (P Q : MvPolynomial S R) (i : S) :
    pair (X i * P) Q = pair P (pderiv i Q) := by rw [mul_comm, pair_mul_X]

theorem pair_comm (P Q : MvPolynomial S R) : pair P Q = pair Q P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => rw [pair_add, hp, hq, pair_add_right]
  | monomial m a =>
    induction Q using MvPolynomial.induction_on' with
    | add p q hp hq => rw [pair_add_right, hp, hq, pair_add]
    | monomial n b =>
      rw [pair_monomial, pair_monomial, coeff_monomial, coeff_monomial]
      by_cases h : m = n
      · subst n; simp; ring
      · simp [h, Ne.symm h]

end LeanK6.InvariantProjection

