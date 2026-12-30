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

public import LeanK6.Divisibility.PrimeValuations.BoundedPowers
public import Mathlib.Tactic.Linarith

public section

/-!
# The eigenvector argument at a finite place, §7.2

Superadditivity under composition keeps every power in the unit ball.
In a fixed finite-dimensional space this bounds every matrix entry.
Apply the powers to an eigenvector in this same basis.
-/
namespace LeanK6.TracePairing
open Matrix
variable {K : Type*} [Field K] {p : ℕ} {v : K → ℝ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A nonzero eigenvalue of a power-bounded matrix has nonnegative
valuation. The finite-part function may assign any value to zero. -/
theorem eigenvalue_nonnegative (hv : NormalizedAt p v) (ha : Nonarch v)
    {T : Matrix ι ι K}
    (hb : ∀ i j, ∃ c : ℝ, ∀ m : ℕ, AtLeast v c ((T ^ m) i j))
    {r : K} (hr : r ≠ 0) {x : ι → K} (hx : x ≠ 0)
    (hTx : T *ᵥ x = r • x) : 0 ≤ v r := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have powers (m : ℕ) : (T ^ m) *ᵥ x = r ^ m • x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mulVec_mulVec, hTx, mulVec_smul, ih, smul_smul, pow_succ']
  choose c hc using hb i
  obtain ⟨b,hb'⟩ := (Set.finite_range (fun j => c j + v (x j))).bddBelow
  have lower (m : ℕ) : b ≤ (m : ℝ) * v r + v (x i) := by
    have h : AtLeast v b (((T ^ m) *ᵥ x) i) := by
      change AtLeast v b (∑ j, (T ^ m) i j * x j)
      apply Finset.sum_induction _ (AtLeast v b) (ha b) (Or.inl rfl)
      intro j _
      by_cases hj : x j = 0
      · exact Or.inl (by rw [hj, mul_zero])
      by_cases he : (T ^ m) i j = 0
      · exact Or.inl (by rw [he, zero_mul])
      right
      rw [hv.mul _ _ he hj]
      exact (hb' (Set.mem_range_self j)).trans
        (add_le_add_left ((hc j m).resolve_left he) _)
    rw [powers, Pi.smul_apply, smul_eq_mul] at h
    have H := h.resolve_left (mul_ne_zero (pow_ne_zero m hr) hi)
    rwa [hv.mul _ _ (pow_ne_zero m hr) hi, hv.pow hr] at H
  by_contra! hn
  obtain ⟨m,hm⟩ := exists_nat_gt ((v (x i) - b) / (-v r))
  have H := (div_lt_iff₀ (neg_pos.mpr hn)).mp hm
  linarith only [H, lower m]

variable {I : Type*} {M : I → Type*} [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

/-- The preceding general lemma controls an entry on any chosen block. -/
theorem bounded_entries (hv : NormalizedAt p v) (ha : Nonarch v)
    {T : PairBlocks M K} (hT : InBoundedMonoid v T)
    (J : I) (i j : M J × M J) :
    ∃ c : ℝ, ∀ m : ℕ, AtLeast v c ((T J J ^ m) i j) := by
  let f : PairBlocks M K →ₗ[K] K :=
    { toFun := fun X => X J J i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨c,hc⟩ := bounded_linear_powers hv ha hT f
  refine ⟨c, fun m => Or.inr ?_⟩
  have h := hc m
  change c ≤ v ((T ^ m) J J i j) at h
  simpa only [Pi.pow_apply] using h

/-- The trace identity produces the flip and an eigenvector. The uniform
entry bounds give the claimed inequality at the chosen prime. -/
theorem prime_bound_of_trace [CharZero K] [Fintype I] [DecidableEq I]
    {N : ℕ} {d : I → ℕ} (hN : N ≠ 0) (J : I) (hd : d J ≠ 0) (a : M J)
    {T : PairBlocks M K} (h : HasTraceIdentity (N : K) (fun i => (d i : K)) T)
    (hv : NormalizedAt p v) (ha : Nonarch v) (ht : InBoundedMonoid v T) :
    (d J).factorization p ≤ N.factorization p := by
  have hw : (d J : K) ≠ 0 := Nat.cast_ne_zero.mpr hd
  obtain ⟨x,hx,hTx⟩ := eigenvector hw (restrict_diagonal h J) a
  have hr := div_ne_zero (Nat.cast_ne_zero.mpr hN) hw
  have le := eigenvalue_nonnegative hv ha (bounded_entries hv ha ht J) hr hx hTx
  rw [hv.ratio hN hd, sub_nonneg] at le
  exact Nat.cast_le.mp le

end LeanK6.TracePairing
