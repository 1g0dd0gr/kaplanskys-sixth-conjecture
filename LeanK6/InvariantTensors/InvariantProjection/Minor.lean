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
public import LeanK6.InvariantTensors.InvariantProjection.Row

/-! # Ordered minors and the determinant differential -/
@[expose] public section
noncomputable section
namespace LeanK6.InvariantProjection
open MvPolynomial

variable {D R : Type*} [Fintype D] [DecidableEq D] [CommRing R] {k : ℕ}

def minor (R : Type*) [CommRing R] (a b : Fin k → D) : Poly D R :=
  ((generic D R).submatrix a b).det

theorem minor_repeat (a b : Fin k → D) (h : ¬ Function.Injective b) :
    minor R a b = 0 := by
  classical
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i, j, he, hn⟩ := h
  exact Matrix.det_zero_of_column_eq hn (fun u => by simp [he])

theorem minor_first_row (a b : Fin (k+1) → D) :
    minor R a b = ∑ j : Fin (k+1), (-1 : Poly D R) ^ (j : ℕ) *
      X (a 0, b j) * minor R (a ∘ Fin.succ) (b ∘ j.succAbove) := by
  rw [minor, Matrix.det_succ_row_zero]
  simp [Matrix.submatrix_submatrix, minor]

theorem minor_first_col (a b : Fin (k+1) → D) :
    minor R a b = ∑ j : Fin (k+1), (-1 : Poly D R) ^ (j : ℕ) *
      X (a j, b 0) * minor R (a ∘ j.succAbove) (b ∘ Fin.succ) := by
  rw [minor, Matrix.det_succ_column_zero]
  simp [Matrix.submatrix_submatrix, minor]

theorem minor_pderiv_zero (a b : Fin k → D) (i z : D) (hi : ∀ u, a u ≠ i) :
    pderiv (i,z) (minor R a b) = 0 := by
  have he : minor R a b = ∑ σ : Equiv.Perm (Fin k), C ((σ.sign : ℤ) : R) *
      ∏ j, X (a (σ j), b j) := by
    rw [minor, Matrix.det_apply']
    simp
  rw [he, map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [pderiv_C_mul, pderiv_prod_zero _ (fun j => (a (σ j),b j)) _ ?_, mul_zero]
  exact fun j _ h => hi (σ j) (congrArg Prod.fst h)

theorem first_entry_deriv (a : Fin (k+1) → D) (ha : Function.Injective a)
    (b : Fin k → D) (z : D) (hz : z ∉ Set.range b) :
    pderiv (a 0,z) (minor R a (Fin.cons z b)) = minor R (a ∘ Fin.succ) b := by
  classical
  have hr (u : Fin k) : (a ∘ Fin.succ) u ≠ a 0 := fun e => (Fin.succ_ne_zero u) (ha e)
  have hc : (Fin.cons z b : Fin (k+1) → D) ∘ (0 : Fin (k+1)).succAbove = b := by
    ext j
    simp
  rw [minor_first_row, map_sum, Fin.sum_univ_succ]
  have hs (j : Fin k) : b j ≠ z := fun h => hz ⟨j,h⟩
  simp [pderiv_mul, minor_pderiv_zero _ _ _ _ hr, hc, pderiv_X, Pi.single_apply, hs, fun j => Ne.symm (hs j)]

theorem sum_first_deriv (a : Fin (k+1) → D) (ha : Function.Injective a) (b : Fin k → D) :
    ∑ z : D, pderiv (a 0,z) (minor R a (Fin.cons z b)) =
      (Fintype.card D - k : ℕ) * minor R (a ∘ Fin.succ) b := by
  classical
  by_cases hb : Function.Injective b
  · have he (z : D) : pderiv (a 0,z) (minor R a (Fin.cons z b)) =
        if z ∉ Set.range b then minor R (a ∘ Fin.succ) b else 0 := by
      rw [ite_not]
      split
      next h =>
        obtain ⟨j, rfl⟩ := h
        have hrep : ¬Function.Injective (Fin.cons (b j) b : Fin (k+1) → D) :=
          fun hinj => (Fin.succ_ne_zero j) (hinj (by simp))
        rw [minor_repeat _ _ hrep, map_zero]
      next h => exact first_entry_deriv a ha b z h
    simp_rw [he]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hset : Finset.univ.filter (fun z => z ∉ Set.range b) =
        (Finset.univ.image b)ᶜ := by ext; simp
    rw [hset, Finset.card_compl, Finset.card_image_of_injective _ hb,
      Finset.card_univ, Fintype.card_fin]
  · have hrep (z : D) : ¬Function.Injective (Fin.cons z b : Fin (k+1) → D) := by
      intro h
      apply hb
      intro x y he
      exact Fin.succ_injective _ (h (by simpa using he))
    simp [minor_repeat (R := R) _ b hb, minor_repeat (R := R) a _ (hrep _)]

theorem sum_first_det (a : Fin (k+1) → D) (ha : Function.Injective a)
    (b : Fin k → D) (r : ℕ) :
    ∑ z : D, minor R a (Fin.cons z b) * pderiv (a 0,z) (Δ D R ^ r) =
      (r : Poly D R) * (minor R (a ∘ Fin.succ) b * Δ D R ^ r) := by
  have hc (z : D) : (Fin.cons z b : Fin (k+1) → D) ∘ Fin.succ = b := by
    ext j
    simp
  simp_rw [minor_first_col a (Fin.cons _ b), Fin.cons_zero, hc, Finset.sum_mul]
  rw [Finset.sum_comm]
  have he (j : Fin (k+1)) :
      (∑ z, (-1 : Poly D R) ^ j.val * X (a j,z) * minor R (a ∘ j.succAbove) b *
          pderiv (a 0,z) (Δ D R ^ r)) =
        (-1 : Poly D R) ^ j.val * minor R (a ∘ j.succAbove) b *
          (if a j = a 0 then (r : Poly D R) * Δ D R ^ r else 0) := by
    rw [← row_det_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [Fin.sum_univ_succ]
  simp [ha.eq_iff]
  ring

theorem sum_first_weighted (a : Fin (k+1) → D) (ha : Function.Injective a)
    (b : Fin k → D) (r : ℕ) :
    ∑ z : D, pderiv (a 0,z) (minor R a (Fin.cons z b) * Δ D R ^ r) =
      C ((Fintype.card D - k + r : ℕ) : R) * (minor R (a ∘ Fin.succ) b * Δ D R ^ r) := by
  simp_rw [pderiv_mul, Finset.sum_add_distrib, ← Finset.sum_mul, sum_first_deriv a ha,
    sum_first_det a ha]
  rw [map_natCast, Nat.cast_add]
  ring

end LeanK6.InvariantProjection

