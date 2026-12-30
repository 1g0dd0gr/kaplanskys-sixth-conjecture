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

public import LeanK6.Algebra.Antipode.TraceDualElement
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-!
# From a bounded power entry to divisibility

The ambient field, label index, and operator can vary by prime.
-/

namespace LeanK6.TracePairing
open Matrix

variable {K : Type*} [Field K] [CharZero K] {p : ℕ}

/-- Only the finite part of the additive valuation is used. The value at
zero is immaterial. We do not need the ultrametric triangle inequality in
this last step, as the entry bound is an explicit hypothesis. -/
structure NormalizedAt (p : ℕ) (v : K → ℝ) : Prop where
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y
  nat : ∀ n : ℕ, n ≠ 0 → v (n : K) = (n.factorization p : ℝ)

omit [CharZero K] in
theorem NormalizedAt.pow {v : K → ℝ} (hv : NormalizedAt p v)
    {x : K} (hx : x ≠ 0) (m : ℕ) :
    v (x ^ m) = (m : ℝ) * v x := by
  induction m with
  | zero => simpa using hv.nat 1 one_ne_zero
  | succ m ih =>
    rw [pow_succ, hv.mul _ _ (pow_ne_zero m hx) hx, ih,
        Nat.cast_succ, add_mul, one_mul]

theorem NormalizedAt.ratio {v : K → ℝ} (hv : NormalizedAt p v)
    {N d : ℕ} (hN : N ≠ 0) (hd : d ≠ 0) :
    v ((N : K) / (d : K)) =
      (N.factorization p : ℝ) - (d.factorization p : ℝ) := by
  have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have e := hv.mul _ _ (div_ne_zero (Nat.cast_ne_zero.mpr hN) hd') hd'
  rw [div_mul_cancel₀ _ hd', hv.nat N hN, hv.nat d hd] at e
  exact eq_sub_of_add_eq e.symm

/-- A bound on a diagonal block, uniform over all powers, implies the required inequality
at one prime. -/
theorem valuation_le_of_power_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {v : K → ℝ}
    (hv : NormalizedAt p v) {N d : ℕ} (hN : N ≠ 0) (hd : d ≠ 0)
    {T : Matrix (ι × ι) (ι × ι) K}
    (h : LocalTest (N : K) (d : K) T) (a : ι)
    (hb : ∃ c : ℝ, ∀ m : ℕ, c ≤ v ((T ^ m) (a,a) (a,a))) :
    d.factorization p ≤ N.factorization p := by
  obtain ⟨c,hc⟩ := hb
  have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hx : (N : K) / (d : K) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hN) hd'
  by_contra! hgt
  have E : (N.factorization p : ℝ) < (d.factorization p : ℝ) :=
    Nat.cast_lt.mpr hgt
  have hpos := sub_pos.mpr E
  obtain ⟨m,hm⟩ := exists_nat_gt ((-c) /
    ((d.factorization p : ℝ) - (N.factorization p : ℝ)))
  have H := hc m
  rw [power_entry hd' h, hv.pow hx, hv.ratio hN hd] at H
  have H' := neg_le_neg H
  rw [← mul_neg, neg_sub] at H'
  exact (not_lt_of_ge H') ((div_lt_iff₀ hpos).mp hm)

/-- Arithmetic gluing. -/
theorem dvd_of_local_inequalities {N d : ℕ} (hN : N ≠ 0) (hd : d ≠ 0)
    (h : ∀ p : ℕ, Nat.Prime p → d.factorization p ≤ N.factorization p) :
    d ∣ N := by
  apply (Nat.factorization_le_iff_dvd hd hN).mp
  intro q
  by_cases hq : Nat.Prime q
  · exact h q hq
  · rw [Nat.factorization_eq_zero_of_not_prime d hq]
    exact Nat.zero_le _


/-- The field and operator may depend on the prime. The trace test ranges over all pairs
of block endomorphisms. A uniform bound on one diagonal entry suffices. -/
structure BlockData (p N d : ℕ) where
  scalar : Type
  [field : Field scalar]
  [charZero : CharZero scalar]
  labels : Type
  [finiteLabels : Fintype labels]
  [decideLabels : DecidableEq labels]
  mult : labels → Type
  [finiteMult : ∀ i, Fintype (mult i)]
  [decideMult : ∀ i, DecidableEq (mult i)]
  weight : labels → ℕ
  J : labels
  dimension : weight J = d
  a : mult J
  v : scalar → ℝ
  normalized : NormalizedAt p v
  T : PairBlocks mult scalar
  tested : HasTraceIdentity (N : scalar) (fun i => (weight i : scalar)) T
  bounded : ∃ c : ℝ, ∀ m : ℕ, c ≤ v ((T J J ^ m) (a,a) (a,a))

theorem dvd_of_blockData {N d : ℕ} (hN : N ≠ 0) (hd : d ≠ 0)
    (h : ∀ p : ℕ, Nat.Prime p → Nonempty (BlockData p N d)) :
    d ∣ N := by
  apply dvd_of_local_inequalities hN hd
  intro q hq
  obtain ⟨D⟩ := h q hq
  let := D.field
  let := D.charZero
  let := D.finiteLabels
  let := D.decideLabels
  let := D.finiteMult
  let := D.decideMult
  have test := restrict_diagonal D.tested D.J
  rw [D.dimension] at test
  exact valuation_le_of_power_bound D.normalized hN hd test D.a D.bounded

end LeanK6.TracePairing
