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

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Cauchy–Schwarz on the simple multiplicities of two semisimple modules.
The rectangular matrix records dimensions of spaces of intertwiners.
A nonzero entry identifies the two corresponding simple modules. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Orbit

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem rational_squares (L : I → J → ℚ) (M : I → ℚ) (C : J → ℚ)
    (hL : ∀ i j, 0 ≤ L i j) (hM : ∀ i, 0 ≤ M i) (hC : ∀ j, 0 ≤ C j)
    (h : ∀ i j, L i j ≠ 0 → M i = ∑ a, L a j ∧ (∑ b, L i b) = C j) :
    (∑ i, ∑ j, L i j) ^ 2 ≤ (∑ i, M i) * ∑ j, C j := by
  let K (j : J) := ∑ i, L i j
  let g (i : I) := ∑ j, L i j * C j / K j
  have hK (j) : 0 ≤ K j := Finset.sum_nonneg fun i _ => hL i j
  have hg (i) : 0 ≤ g i :=
    Finset.sum_nonneg fun j _ => div_nonneg (mul_nonneg (hL i j) (hC j)) (hK j)
  have hs (i) : (∑ j, L i j) ^ 2 ≤ M i * g i := by
    apply le_of_eq
    unfold g
    rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : L i j = 0
    · rw [hij, zero_mul, zero_mul, zero_div, mul_zero]
    obtain ⟨a, b⟩ := h i j hij
    have positive : 0 < K j :=
      lt_of_lt_of_le (lt_of_le_of_ne (hL i j) (Ne.symm hij))
        (Finset.single_le_sum (fun u _ => hL u j) (Finset.mem_univ i))
    rw [b, show M i = K j from a, mul_div_cancel₀ _ positive.ne']
  have total : (∑ i, g i) ≤ ∑ j, C j := by
    unfold g
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    change K j * C j / K j ≤ C j
    by_cases z : K j = 0
    · simpa only [z, div_zero] using hC j
    rw [mul_div_cancel_left₀ _ z]
  exact (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (fun i _ => hM i)
    (fun i _ => hg i) (fun i _ => hs i)).trans
      (mul_le_mul_of_nonneg_left total (Finset.sum_nonneg fun i _ => hM i))

theorem multiplicity_squares (L : I → J → ℕ) (M : I → ℕ) (C : J → ℕ)
    (h : ∀ i j, L i j ≠ 0 → M i = ∑ a, L a j ∧ (∑ b, L i b) = C j) :
    (∑ i, ∑ j, L i j) ^ 2 ≤ (∑ i, M i) * ∑ j, C j := by
  have h' := rational_squares (fun i j => (L i j : ℚ)) (fun i => M i) (fun j => C j)
    (fun _ _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
    (fun i j h₀ => by
      obtain ⟨a, b⟩ := h i j (by exact_mod_cast h₀)
      exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩)
  exact_mod_cast h'

end LeanK6.ColoredSpheres.Orbit
end
