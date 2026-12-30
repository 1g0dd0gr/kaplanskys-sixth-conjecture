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
public import LeanK6.InvariantTensors.InvariantProjection.Summed
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Fintype.Perm

/-! # Normalization of the determinant functional -/
@[expose] public section
noncomputable section
namespace LeanK6.InvariantProjection
open MvPolynomial
variable {D R : Type*} [Fintype D] [DecidableEq D] [CommRing R] {k : ℕ}

theorem squares_eq (a : Fin k → D) (ha : Function.Injective a) (r : ℕ) :
    squares R a r = (k.factorial : R) * (∏ x ∈ Finset.range k,
      ((Fintype.card D - x + r : ℕ) : R)) * pair (Δ D R ^ r) (Δ D R ^ r) := by
  induction k with
  | zero => simp [squares_zero]
  | succ k ih =>
    have he := ih (a ∘ Fin.succ) (ha.comp (Fin.succ_injective _))
    rw [squares_succ a ha, he, Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ]
    ring

theorem perm_minor (D R : Type*) [Fintype D] [DecidableEq D] [CommRing R]
    (σ : Equiv.Perm D) :
    ((generic D R).submatrix id σ).det = C ((σ.sign : ℤ) : R) * Δ D R := by
  rw [Matrix.det_permute', map_intCast]
  rfl

theorem squares_full (d r : ℕ) :
    squares R (id : Fin d → Fin d) r =
      (d.factorial : R) * pair (Δ (Fin d) R ^ (r+1)) (Δ (Fin d) R ^ (r+1)) := by
  classical
  let f : Equiv.Perm (Fin d) → (Fin d → Fin d) := fun σ => σ
  have hf : Function.Injective f := fun _ _ e => Equiv.ext (congrFun e)
  let s := Finset.univ.image f
  have hs (b : Fin d → Fin d) (hb : b ∉ s) : ¬Function.Injective b := by
    intro hinj
    exact hb (Finset.mem_image.mpr ⟨Equiv.ofBijective b
      (Finite.injective_iff_bijective.mp hinj), Finset.mem_univ _, rfl⟩)
  let v (b : Fin d → Fin d) := minor R id b * Δ (Fin d) R ^ r
  have hv (σ : Equiv.Perm (Fin d)) :
      v (f σ) = C ((σ.sign : ℤ) : R) * Δ (Fin d) R ^ (r+1) := by
    unfold v minor f
    rw [perm_minor, mul_assoc, pow_succ']
  change ∑ b, pair (v b) (v b) = _
  rw [← Finset.sum_subset (Finset.subset_univ s)
    (fun b _ hb => by simp [v, minor_repeat _ _ (hs b hb)])]
  unfold s
  rw [Finset.sum_image hf.injOn]
  have he (σ : Equiv.Perm (Fin d)) :
      pair (v (f σ)) (v (f σ)) =
        pair (Δ (Fin d) R ^ (r+1)) (Δ (Fin d) R ^ (r+1)) := by
    rw [hv, pair_C_mul, pair_C_mul_right, ← mul_assoc, ← Int.cast_mul,
      ← Units.val_mul, Int.units_mul_self]
    simp
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]

/-- The unscaled integral normalizing factor. -/
def mass (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => (∏ i ∈ Finset.range d, (d - i + r)) * mass d r

theorem mass_pos (d r : ℕ) : 0 < mass d r := by
  induction r with
  | zero => simp [mass]
  | succ r ih =>
    rw [mass]
    apply Nat.mul_pos _ ih
    exact Finset.prod_pos fun i hi => by have := Finset.mem_range.mp hi; omega

/-- The self-pairing of the r-th power of the determinant equals `mass d r`. -/
theorem pair_det_det [CharZero R] [IsDomain R] (d r : ℕ) :
    pair (Δ (Fin d) R ^ r) (Δ (Fin d) R ^ r) = (mass d r : R) := by
  induction r with
  | zero =>
    rw [mass, pow_zero, ← (map_one (C : R →+* Poly (Fin d) R)), pair_C]
    simp
  | succ r ih =>
    have h := squares_eq (R := R) (id : Fin d → Fin d) Function.injective_id r
    rw [squares_full, Fintype.card_fin, ih, mul_assoc] at h
    rw [mass, Nat.cast_mul, Nat.cast_prod]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)) h

end LeanK6.InvariantProjection

