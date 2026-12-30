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
public import LeanK6.InvariantTensors.InvariantProjection.Determinant

/-! # Infinitesimal row operations on a determinant -/
@[expose] public section
noncomputable section
namespace LeanK6.InvariantProjection
open MvPolynomial
variable {D R : Type*} [Fintype D] [DecidableEq D] [CommRing R]

omit [Fintype D] [DecidableEq D] in
theorem pderiv_prod_zero {T : Type*} (s : Finset T) (f : T → D × D)
    (a : D × D) (h : ∀ j ∈ s, f j ≠ a) :
    pderiv a (∏ j ∈ s, (X (f j) : Poly D R)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, pderiv_mul, pderiv_X_of_ne (h j (by simp)),
      ih (fun k hk => h k (Finset.mem_insert_of_mem hk)), mul_zero, zero_mul, zero_add]

theorem row_term (σ : Equiv.Perm D) (i j : D) :
    (∑ z, X (j,z) * pderiv (i,z) (∏ k, (X (k,σ k) : Poly D R))) =
      ∏ k, ((generic D R).updateRow i (generic D R j)) k (σ k) := by
  let s := Finset.univ.erase i
  let f : D → D × D := fun k => (k,σ k)
  have he (z : D) : pderiv (i,z) (∏ k ∈ s, (X (f k) : Poly D R)) = 0 := by
    apply pderiv_prod_zero
    exact fun k hk h => (Finset.mem_erase.mp hk).1 (congrArg Prod.fst h)
  have hprod : (∏ k ∈ s, ((generic D R).updateRow i (generic D R j)) k (σ k)) =
      ∏ k ∈ s, (X (f k) : Poly D R) := by
    apply Finset.prod_congr rfl
    intro k hk
    simp [Matrix.updateRow_ne (Finset.mem_erase.mp hk).1, f]
  conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Matrix.updateRow_self, generic_apply]
  rw [hprod, ← Finset.mul_prod_erase _ (fun k => (X (k, σ k) : Poly D R)) (Finset.mem_univ i)]
  change (∑ z, X (j,z) * pderiv (i,z)
    (X (i,σ i) * ∏ k ∈ s, (X (f k) : Poly D R))) = _
  simp [pderiv_mul, he, pderiv_X, Pi.single_apply, ite_mul, mul_ite]

theorem row_det (i j : D) :
    ∑ z, X (j,z) * pderiv (i,z) (Δ D R) = if j = i then Δ D R else 0 := by
  have h : ((generic D R).updateRow i (generic D R j)).det =
      if j = i then Δ D R else 0 := by
    split
    next h => subst j; simp [Δ]
    next h => exact Matrix.det_updateRow_eq_zero h
  rw [← h]
  conv_rhs => rw [← Matrix.det_transpose, Matrix.det_apply']
  have hΔ : Δ D R = ∑ σ : Equiv.Perm D, C ((σ.sign : ℤ) : R) *
      ∏ k, X (k, σ k) := by
    rw [Δ, ← Matrix.det_transpose, Matrix.det_apply']
    simp [Matrix.transpose_apply]
  simp only [hΔ, map_sum, pderiv_C_mul, Finset.mul_sum, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp_rw [mul_left_comm (X _ : Poly D R) (C ((σ.sign : ℤ) : R)), ← Finset.mul_sum,
    row_term]
  rw [map_intCast]

theorem row_det_pow (r : ℕ) (i j : D) :
    ∑ z, X (j,z) * pderiv (i,z) (Δ D R ^ r) =
      if j = i then (r : Poly D R) * Δ D R ^ r else 0 := by
  cases r with
  | zero => simp
  | succ r =>
    simp only [pderiv_pow, Nat.succ_sub_one]
    simp_rw [mul_left_comm (X _ : Poly D R) ((r.succ : Poly D R) * Δ D R ^ r),
      ← Finset.mul_sum, row_det]
    split <;> simp [mul_assoc, pow_succ]

end LeanK6.InvariantProjection

