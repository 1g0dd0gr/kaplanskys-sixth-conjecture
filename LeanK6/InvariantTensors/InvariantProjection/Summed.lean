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
public import LeanK6.InvariantTensors.InvariantProjection.Minor

/-!
# Summing the squared Fischer pairings over ordered columns

At a fixed ordered list of rows, each position of the expansion of
the first row contributes the same sum, by cyclically moving the
corresponding column to the first place.
-/
@[expose] public section
noncomputable section
namespace LeanK6.InvariantProjection
open MvPolynomial
variable {D R : Type*} [Fintype D] [DecidableEq D] [CommRing R] {k : ℕ}

def squares (R : Type*) [CommRing R] (a : Fin k → D) (r : ℕ) : R :=
  ∑ b : Fin k → D, pair (minor R a b * Δ D R ^ r) (minor R a b * Δ D R ^ r)

def firstTerm (R : Type*) [CommRing R] (a b : Fin (k+1) → D) (r : ℕ) : R :=
  pair (minor R (a ∘ Fin.succ) (b ∘ Fin.succ) * Δ D R ^ r)
    (pderiv (a 0, b 0) (minor R a b * Δ D R ^ r))

theorem minor_cycle (a b : Fin (k+1) → D) (j : Fin (k+1)) :
    minor R a (b ∘ j.cycleRange.symm) =
      C ((-1 : R) ^ j.val) * minor R a b := by
  have h := Matrix.det_permute' j.cycleRange.symm ((generic D R).submatrix a b)
  simpa [minor, Matrix.submatrix_submatrix, Fin.sign_cycleRange] using h

theorem expand_pair (a b : Fin (k+1) → D) (r : ℕ) :
    pair (minor R a b * Δ D R ^ r) (minor R a b * Δ D R ^ r) =
      ∑ j : Fin (k+1), firstTerm R a (b ∘ j.cycleRange.symm) r := by
  have h₁ : minor R a b * Δ D R ^ r = ∑ j : Fin (k+1), C ((-1 : R) ^ j.val) *
      (X (a 0, b j) * (minor R (a ∘ Fin.succ) (b ∘ j.succAbove) * Δ D R ^ r)) := by
    rw [minor_first_row, Finset.sum_mul]
    simp [mul_assoc]
  rw [congrArg (fun P => pair P (minor R a b * Δ D R ^ r)) h₁, pair_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : (b ∘ j.cycleRange.symm) ∘ Fin.succ = b ∘ j.succAbove := by
    ext i
    simp [Fin.cycleRange_symm_succ]
  unfold firstTerm
  rw [he, Function.comp_apply, Fin.cycleRange_symm_zero, minor_cycle, mul_assoc,
    pderiv_C_mul, pair_C_mul_right, pair_C_mul, pair_X_mul]

theorem sum_firstTerm (a : Fin (k+1) → D) (ha : Function.Injective a) (r : ℕ) :
    (∑ b : Fin (k+1) → D, firstTerm R a b r) =
      ((Fintype.card D - k + r : ℕ) : R) * squares R (a ∘ Fin.succ) r := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => D)), Fintype.sum_prod_type,
    Finset.sum_comm, squares, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have he (z : D) : firstTerm R a (Fin.cons z b) r =
      pair (minor R (a ∘ Fin.succ) b * Δ D R ^ r)
        (pderiv (a 0,z) (minor R a (Fin.cons z b) * Δ D R ^ r)) := by
    have hv : (Fin.cons z b : Fin (k+1) → D) ∘ Fin.succ = b := by ext i; simp
    rw [firstTerm, hv, Fin.cons_zero]
  simp_rw [Fin.consEquiv_apply, he]
  rw [← pair_sum_right, sum_first_weighted a ha, pair_C_mul_right]

theorem squares_succ (a : Fin (k+1) → D) (ha : Function.Injective a) (r : ℕ) :
    squares R a r = ((k+1 : ℕ) : R) * ((Fintype.card D - k + r : ℕ) : R) *
      squares R (a ∘ Fin.succ) r := by
  unfold squares
  simp_rw [expand_pair]
  rw [Finset.sum_comm]
  let f : (Fin (k+1) → D) → R := fun b => firstTerm R a b r
  have he (j : Fin (k+1)) :
      (∑ b : Fin (k+1) → D, firstTerm R a (b ∘ j.cycleRange.symm) r) = ∑ b, f b :=
    Equiv.sum_comp (Equiv.arrowCongr j.cycleRange (Equiv.refl D)) f
  simp_rw [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold f
  rw [sum_firstTerm a ha, mul_assoc]
  rfl

theorem squares_zero (a : Fin 0 → D) (r : ℕ) :
    squares R a r = pair (Δ D R ^ r) (Δ D R ^ r) := by
  simp [squares, minor]

end LeanK6.InvariantProjection

