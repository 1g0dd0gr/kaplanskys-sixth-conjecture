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

public import LeanK6.InvariantTensors.Contractions.Cut

@[expose] public section

/-!
# Integral contraction lemma from ribbon expansion (§5.2)

The argument uses integrality of closed coupon-free link values and a meridian
expansion expressing contractions in terms of such links.
-/

noncomputable section
namespace LeanK6.IntegralTensors
open LeanK6.TracePairing
variable {K : Type*} [Field K] [CharZero K]
variable {N p : ℕ} {v : K → ℝ} {Allowed : K → Prop}

section Arithmetic

omit [CharZero K] in
theorem integral_product (hv : NormalizedAt p v) {x y : K}
    (hx : AtLeast v 0 x) (hy : AtLeast v 0 y) : AtLeast v 0 (x*y) := by
  by_cases h : x = 0
  · exact Or.inl (by simp [h])
  by_cases k : y = 0
  · exact Or.inl (by simp [k])
  right
  rw [hv.mul _ _ h k]
  exact add_nonneg (hx.resolve_left h) (hy.resolve_left k)

omit [CharZero K] in
theorem integral_nat (hv : NormalizedAt p v) (n : ℕ) : AtLeast v 0 (n : K) := by
  by_cases hn : n = 0
  · exact Or.inl (by simp [hn])
  right
  rw [hv.nat n hn]
  exact Nat.cast_nonneg _

omit [CharZero K] in
theorem integral_int (hv : NormalizedAt p v) (z : ℤ) : AtLeast v 0 (z : K) := by
  by_cases hz : (z : K) = 0
  · exact Or.inl hz
  right
  have hs : (z : K) ^ 2 = (z.natAbs : K) ^ 2 := by
    cases z with
    | ofNat n => simp
    | negSucc n => simp; ring
  have ht := integral_nat hv (z.natAbs ^ 2)
  rw [Nat.cast_pow, ← hs] at ht
  have hh := ht.resolve_left (pow_ne_zero _ hz)
  rw [hv.pow hz, Nat.cast_ofNat] at hh
  exact nonneg_of_mul_nonneg_right hh (by exact zero_lt_two)

omit [CharZero K] in
theorem integral_many {α : Type*} [Fintype α] (hv : NormalizedAt p v) (X : α → K)
    (h : ∀ i, AtLeast v 0 (X i)) : AtLeast v 0 (∏ i, X i) :=
  Finset.prod_induction _ (AtLeast v 0) (fun _ _ => integral_product hv)
    (by simpa using integral_nat hv 1) (fun i _ => h i)

end Arithmetic

variable {V E : Type*} [Fintype V] [Fintype E] {G : Wiring V E}

/-- The number of edges left after joining along a spanning tree. -/
def excess (V E : Type*) [Fintype V] [Fintype E] :=
  Fintype.card E + 1 - Fintype.card V

/-- The expansion hypothesis replaces each remaining projector by a Hopf-link sum. Its
integer weights account for dimensions and signs. -/
def Expansion (Allowed : K → Prop) (N : ℕ) (G : Wiring V E) (x : K) : Prop :=
  ∃ (n : ℕ) (z : Fin n → ℤ) (J : Fin n → K), (∀ i, Allowed (J i)) ∧
    (N : K) ^ (2 * excess V E) * x =
    (N : K) ^ (2 * G.arityCount 2) * ∑ i, (z i : K) * J i

omit [CharZero K] in
theorem Expansion.clear {x : K} (h : Expansion Allowed N G x)
    (hv : NormalizedAt p v) (ha : Nonarch v)
    (hJ : ∀ j, Allowed j → AtLeast v 0 j) :
    ∃ s : K, AtLeast v 0 s ∧ (N : K) ^ (2 * excess V E) * x =
       (N : K) ^ (2 * G.arityCount 2) * s := by
  obtain ⟨n,z,J,hJ',he⟩ := h
  refine ⟨_,?_,he⟩
  apply Finset.sum_induction _ (AtLeast v 0) (ha 0) (Or.inl rfl)
  exact fun i _ => integral_product hv (integral_int hv _) (hJ _ (hJ' i))

omit [CharZero K] in
theorem Expansion.tree {x : K} (h : Expansion Allowed N G x)
    (hv : NormalizedAt p v) (ha : Nonarch v)
    (hJ : ∀ j, Allowed j → AtLeast v 0 j) (ht : Fintype.card E < Fintype.card V) :
    AtLeast v 0 x := by
  obtain ⟨s,hs,he⟩ := h.clear hv ha hJ
  rw [show excess V E = 0 by unfold excess; omega, mul_zero,pow_zero,one_mul] at he
  rw [he]
  exact integral_product hv (by rw [← Nat.cast_pow]; exact integral_nat hv _) hs

/-- Clear one *fixed* denominator, independent of the number of vertices
and the number of cycles. -/
theorem Expansion.uniform {x : K} (h : Expansion Allowed N G x)
    (hv : NormalizedAt p v) (ha : Nonarch v) (hN : N ≠ 0)
    (hJ : ∀ j, Allowed j → AtLeast v 0 j) (hout : ∀ x, G.outputs x ≤ 2) :
    AtLeast v (-(2 * v (N : K))) x := by
  obtain ⟨s,hs,he⟩ := h.clear hv ha hJ
  have hn : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hb := G.arity_balance hout
  have hle : 2 * excess V E ≤ 2 + 2 * G.arityCount 2 := by
    unfold excess
    omega
  let k := 2 + 2 * G.arityCount 2 - 2 * excess V E
  have hw : (N : K)^2 * x = (N : K)^k * s := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * excess V E) hn)
    calc
      _ = (N : K)^2 * ((N : K)^(2 * excess V E) * x) := mul_left_comm _ _ _
      _ = (N : K)^2 * ((N : K)^(2 * G.arityCount 2) * s) := by rw [he]
      _ = _ := by
        rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add,Nat.add_sub_of_le hle]
  have hz : AtLeast v 0 ((N : K)^2 * x) := by
    rw [hw]
    exact integral_product hv (by rw [← Nat.cast_pow]; exact integral_nat hv _) hs
  by_cases hx : x = 0
  · exact Or.inl hx
  right
  have hr := hz.resolve_left (mul_ne_zero (pow_ne_zero _ hn) hx)
  rw [hv.mul _ _ (pow_ne_zero _ hn) hx,hv.pow hn,Nat.cast_ofNat] at hr
  exact neg_le_iff_add_nonneg.mpr (by rwa [add_comm])

variable {I : E → Type*} [DecidableEq E] [∀ e, Fintype (I e)]

/-- For the copied tensors the expansion identities are required whenever the rewired
multigraph is connected. -/
structure Expands (Allowed : K → Prop) (N : ℕ) (G : Wiring V E)
    (A : Entries V I K) : Prop where
  local_entries : UsesPorts G A
  original : Expansion Allowed N G (contract A)
  rewired : ∀ a n, (G.cycle a n).Connected → UsesPorts (G.cycle a n) (copies A a n) →
    Expansion Allowed N (G.cycle a n) (contract (copies A a n))

theorem connected_integral [IsAlgClosed K] [Nonempty V]
    (hv : NormalizedAt p v) (ha : Nonarch v) (hN : N ≠ 0)
    (hJ : ∀ j, Allowed j → AtLeast v 0 j) (h : G.Connected)
    (hout : ∀ x, G.outputs x ≤ 2) (A : Entries V I K)
    (hx : Expands Allowed N G A) : AtLeast v 0 (contract A) := by
  classical
  by_cases ht : Fintype.card E < Fintype.card V
  · exact hx.original.tree hv ha hJ ht
  obtain ⟨a,ha'⟩ := G.has_nonseparating h (le_of_not_gt ht)
  rw [contract_eq_trace A a]
  apply matrix_trace_nonnegative_of_uniform_bound hv ha (c := -(2 * v (N : K)))
  rintro (_|n) hm
  · exact False.elim ((Nat.lt_irrefl 0) hm)
  rw [← copies_eq_power_trace A a n]
  apply (hx.rewired a n (G.cycle_connected ha' n)
      (hx.local_entries.copies_uses a n)).uniform hv ha hN hJ
  rintro ⟨i,x⟩
  rw [G.cycle_outputs]
  exact hout x

end LeanK6.IntegralTensors
