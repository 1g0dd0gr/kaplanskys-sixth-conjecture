/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/-
The prime avoidance induction is adapted to a prescribed initial parameter from
Mathlib.RingTheory.Ideal.Height, exists_spanRank_le_and_le_height_of_le_height.
Copyright (c) 2025 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors of the original: Wanyi He, Jiedong Jiang, Jingting Wang, Andrew Yang, Shouxin Zhang
-/
module

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
# A curve through the special point (§5.3)

We express the local argument in the coordinate ring by restricting all
primes to those below the chosen point. The dimension of the local ring
of the quotient is the height of the image of the chosen prime.
-/
@[expose] public section

noncomputable section
open Ideal
namespace LeanK6.IntegralTensors

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]

/-- Complete a nonzero element at a point to a system of parameters.
The other parameters are in the ambient ring, so no clearing of
denominators is necessary. -/
theorem extend_parameter (m : Ideal A) (f : A) (hf : f ≠ 0) (_hfm : f ∈ m)
    (r : ℕ) (hr : (r : ℕ∞) + 1 ≤ m.height) :
    ∃ s : Finset A, (s : Set A) ⊆ m ∧ s.card ≤ r ∧
      (r : ℕ∞) + 1 ≤ (span (s : Set A) ⊔ span {f}).height := by
  classical
  induction r with
  | zero =>
    refine ⟨∅, by simp, by simp, ?_⟩
    simpa using Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hf)
  | succ r ih =>
    have hr' : (r : ℕ∞) + 1 + 1 ≤ m.height := by simpa using hr
    obtain ⟨s, hsm, hs, ht⟩ := ih (le_trans (by simp) hr')
    let J := span (s : Set A) ⊔ span {f}
    let S := {p | p ∈ J.minimalPrimes ∧ Ideal.height p = (r : ℕ∞) + 1}
    have hS : S.Finite := Set.Finite.subset J.finite_minimalPrimes_of_isNoetherianRing
      (fun _ h => h.1)
    have hx : ¬(m : Set A) ⊆ ⋃ p ∈ hS.toFinset, (p : Set A) := by
      refine (Ideal.subset_union_prime ⊥ ⊥ ?_).not.mpr ?_
      · rintro p hp - -
        rw [Set.Finite.mem_toFinset] at hp
        exact hp.1.isPrime
      · push Not
        intro p hp e
        have hh := hr.trans (Ideal.height_mono e)
        rw [Set.Finite.mem_toFinset] at hp
        rw [hp.2, ← Nat.cast_succ, ← Nat.cast_succ, ← not_lt] at hh
        exact hh (by norm_cast; omega)
    simp_rw [Set.not_subset, Set.mem_iUnion, not_exists, Set.Finite.mem_toFinset] at hx
    obtain ⟨x, hx₁, hx₂⟩ := hx
    refine ⟨insert x s, by simpa using Set.insert_subset hx₁ hsm,
      (Finset.card_insert_le x s).trans (Nat.succ_le_succ hs), ?_⟩
    rw [Finset.coe_insert, Ideal.span_insert, sup_assoc, sup_comm, Nat.cast_succ,
      Ideal.height_eq_inf_minimalPrimes]
    change (r : ℕ∞) + 1 + 1 ≤ ⨅ p ∈ (J ⊔ span {x}).minimalPrimes, p.height
    refine le_iInf₂ fun p hp => ?_
    have := hp.isPrime
    have hjp : J ≤ p := le_sup_left.trans hp.le
    apply Order.add_one_le_of_lt
    refine lt_of_le_of_ne (ht.trans (Ideal.height_mono hjp)) ?_
    intro e
    apply hx₂ p
    · exact ⟨Ideal.mem_minimalPrimes_of_height_le hjp (e.symm.trans_le ht), e.symm⟩
    · exact hp.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))

/-- The minimal prime over the other parameters avoids the first one.
The principal ideal theorem gives dimension one after quotienting. -/
theorem curve_through_point (m : Ideal A) [m.IsPrime] (f : A) (hf : f ≠ 0)
    (hfm : f ∈ m) :
    ∃ q : Ideal A, q.IsPrime ∧ q ≤ m ∧ f ∉ q ∧
      (m.map (Ideal.Quotient.mk q)).height = 1 := by
  classical
  have hm0 : m.height ≠ 0 := fun h =>
    hf (Ideal.mem_bot.mp ((Ideal.height_eq_zero_iff_eq_bot.mp h) ▸ hfm))
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp m.height_lt_top_of_isPrime.ne
  cases n with
  | zero => exact (hm0 (by simpa [eq_comm] using hn)).elim
  | succ r =>
    have e : m.height = (r : ℕ∞) + 1 := by simpa [eq_comm] using hn
    obtain ⟨s, hsm, hs, ht⟩ := extend_parameter m f hf hfm r e.ge
    have hsm' : span (s : Set A) ≤ m := Ideal.span_le.mpr hsm
    obtain ⟨q, hq, hqm⟩ := Ideal.exists_minimalPrimes_le hsm'
    have := hq.isPrime
    have hqht : q.height ≤ (r : ℕ∞) :=
      (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hq).trans (by exact_mod_cast hs)
    have hfq : f ∉ q := by
      intro h
      have hle : span (s : Set A) ⊔ span {f} ≤ q :=
        sup_le hq.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
      have hb := (ht.trans (Ideal.height_mono hle)).trans hqht
      rw [← Nat.cast_succ] at hb
      exact (Nat.not_succ_le_self r) (by exact_mod_cast hb)
    refine ⟨q, this, hqm, hfq, le_antisymm ?_ ?_⟩
    · apply Ideal.map_height_le_one_of_mem_minimalPrimes (x := f)
      refine Ideal.mem_minimalPrimes_of_height_le
        (sup_le hqm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfm))) ?_
      exact e.trans_le (ht.trans (Ideal.height_mono (sup_le_sup_right hq.le _)))
    · rw [← not_lt, Order.lt_one_iff, Ideal.height_eq_zero_iff_eq_bot]
      intro h
      have hz := Ideal.mem_map_of_mem (Ideal.Quotient.mk q) hfm
      rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hz
      exact hfq hz

end LeanK6.IntegralTensors

