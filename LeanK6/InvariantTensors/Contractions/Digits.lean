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

public import Mathlib.Data.Nat.Choose.Factorization

@[expose] public section

/-!
# The digit-sum formula for polarization denominators (§5.3)

We work with a p-adic valuation in finite-part form. Powers may have
different matrix sizes and different triangular systems. The degree of
the original invariant and the number of coordinates are fixed.
-/

noncomputable section
namespace LeanK6.IntegralTensors

/-- Multinomial coefficient as an iterated product of binomials. -/
def multinom : List ℕ → ℕ
  | [] => 1
  | j :: L => (j + L.sum).choose j * multinom L

theorem multinom_pos (L : List ℕ) : 0 < multinom L := by
  induction L with
  | nil => exact Nat.one_pos
  | cons j L ih => exact mul_pos (Nat.choose_pos (Nat.le_add_right _ _)) ih

theorem multinom_factorial (L : List ℕ) :
    multinom L * (L.map Nat.factorial).prod = L.sum.factorial := by
  induction L with
  | nil => simp [multinom]
  | cons j L ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,multinom]
    rw [mul_mul_mul_comm,ih]
    simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j L.sum)

/-- Legendre's formula, in the form suited to canceling the total degree. -/
private theorem legendre {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * a.factorial.factorization p + (p.digits a).sum = a := by
  rw [Nat.sub_one_mul_factorization_factorial hp, Nat.sub_add_cancel (Nat.digit_sum_le _ _)]

/-- Subtract the base-p digit sum of the total from the sum of the
digit sums of the multiplicities. This is exactly the denominator
valuation of the polarization multiplied by p − 1. -/
theorem multinom_digits {p : ℕ} (hp : p.Prime) (L : List ℕ) :
    (p - 1) * (multinom L).factorization p + (p.digits L.sum).sum =
      (L.map fun a => (p.digits a).sum).sum := by
  induction L with
  | nil => simp [multinom]
  | cons j L ih =>
    have e : (j + L.sum).choose j * j.factorial * L.sum.factorial =
        (j + L.sum).factorial := by
      simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j L.sum)
    have hx := legendre hp (j + L.sum)
    have hpos := (Nat.choose_pos (Nat.le_add_right j L.sum)).ne'
    rw [← e, Nat.factorization_mul (mul_ne_zero hpos (Nat.factorial_ne_zero j))
      (Nat.factorial_ne_zero L.sum), Nat.factorization_mul hpos (Nat.factorial_ne_zero j),
      Finsupp.add_apply, Finsupp.add_apply, mul_add, mul_add] at hx
    simp only [List.sum_cons, List.map_cons, multinom,
      Nat.factorization_mul hpos (multinom_pos L).ne', Finsupp.add_apply, mul_add]
    have h₁ := legendre hp j
    have h₂ := legendre hp L.sum
    omega

private theorem digits_bound {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p.digits a).sum ≤ (p-1) * (Nat.log p a + 1) := by
  have h (l : List ℕ) (hl : ∀ x ∈ l, x < p) :
      l.sum ≤ (p-1) * l.length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have hx := hl x List.mem_cons_self
      have h' := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      rw [List.sum_cons, List.length_cons, mul_add, mul_one]
      omega
  by_cases ha : a = 0
  · simp [ha]
  rw [← Nat.length_digits p a hp.one_lt ha]
  exact h _ fun _ hu => Nat.digits_lt_base hp.one_lt hu

/-- The number of entries in a histogram is the fixed number of
coordinates. Each entry contributes at most one base-p digit length. -/
theorem multinom_cost (p : ℕ) (L : List ℕ) :
    (multinom L).factorization p ≤ L.length * (Nat.log p L.sum + 1) := by
  by_cases hp : p.Prime
  · have h (l : List ℕ) (hL : l.sum ≤ L.sum) :
        (l.map fun a => (p.digits a).sum).sum ≤
          (p-1) * (l.length * (Nat.log p L.sum + 1)) := by
      induction l with
      | nil => simp
      | cons x l ih =>
        rw [List.sum_cons] at hL
        have hx : x ≤ L.sum := by omega
        have hx' := (digits_bound hp x).trans (Nat.mul_le_mul_left (p-1)
          (Nat.add_le_add_right (Nat.log_mono_right hx) 1))
        rw [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul,mul_add,add_comm]
        exact Nat.add_le_add (ih (by omega)) hx'
    apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hp.one_lt)
    refine (Nat.le_add_right _ (p.digits L.sum).sum).trans ?_
    rw [multinom_digits hp L]
    exact h L le_rfl
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.zero_le _


end LeanK6.IntegralTensors
