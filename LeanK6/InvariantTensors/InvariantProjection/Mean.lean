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
public import LeanK6.InvariantTensors.InvariantProjection.Mass
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The determinant projection over the generic field

With r powers of the determinant cleared, projection onto that
one-dimensional character amounts to a normalized Fischer pairing.
Tests on invertible matrices suffice, by polynomial identity.
-/
@[expose] public section
noncomputable section
namespace LeanK6.InvariantProjection
open MvPolynomial
variable {d : ℕ} {K : Type*} [Field K] [CharZero K] [Infinite K]

abbrev Mat (d : ℕ) (K : Type*) := Matrix (Fin d) (Fin d) K

def value (g : Mat d K) : Poly (Fin d) K →+* K :=
  eval (fun i => g i.1 i.2)

theorem funext_GL (P Q : Poly (Fin d) K)
    (he : ∀ g : Mat d K, g.det ≠ 0 → value g P = value g Q) : P = Q := by
  have hΔ : Δ (Fin d) K ≠ 0 := by
    intro h
    have hk := eval_det (1 : Mat d K)
    rw [h, map_zero, Matrix.det_one] at hk
    exact zero_ne_one hk
  apply mul_left_cancel₀ hΔ
  apply MvPolynomial.funext
  intro a
  let g : Mat d K := Matrix.of fun i j => a (i,j)
  change value g (Δ (Fin d) K * P) = value g (Δ (Fin d) K * Q)
  have hg : value g (Δ (Fin d) K) = g.det := eval_det g
  rw [map_mul, map_mul, hg]
  by_cases h : g.det = 0
  · simp [h]
  rw [he g h]

def mean (r : ℕ) (P : Poly (Fin d) K) : K :=
  pair P (Δ (Fin d) K ^ r) / (mass d r : K)

theorem mean_constant (r : ℕ) (P : Poly (Fin d) K) (c : K)
    (he : ∀ g : Mat d K, g.det ≠ 0 → value g P = g.det ^ r * c) : mean r P = c := by
  have hP : P = C c * Δ (Fin d) K ^ r := by
    apply funext_GL
    intro g hg
    rw [he g hg, map_mul, map_pow, show value g (Δ (Fin d) K) = g.det from eval_det g,
      show value g (C c) = c from eval_C _, mul_comm]
  rw [mean, hP, pair_C_mul, pair_det_det,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (mass_pos _ _).ne')]

theorem mean_right (r : ℕ) (P Q : Poly (Fin d) K) (h : Mat d K) (hh : h.det ≠ 0)
    (he : ∀ g : Mat d K, g.det ≠ 0 → value (g * h) P = h.det ^ r * value g Q) :
    mean r P = mean r Q := by
  have hp : subst (right h) P = C (h.det ^ r) * Q := by
    apply funext_GL
    intro g hg
    have hst : value g (subst (right h) P) = value (g*h) P := eval_subst_right h g P
    rw [hst, he g hg, map_mul, show value g (C (h.det ^ r)) = h.det ^ r from eval_C _]
  have heq := congrArg (fun W => pair W (Δ (Fin d) K ^ r)) hp
  change pair (subst (right h) P) _ = pair (C (h.det ^ r) * Q) _ at heq
  rw [pair_det_subst, pair_C_mul] at heq
  unfold mean
  rw [mul_left_cancel₀ (pow_ne_zero r hh) heq]

end LeanK6.InvariantProjection

