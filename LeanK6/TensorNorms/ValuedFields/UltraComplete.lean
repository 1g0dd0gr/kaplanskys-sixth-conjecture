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

public import LeanK6.TensorNorms.ValuedFields.UltraSequences
public import Mathlib.Topology.Order.IsLUB

@[expose] public section

/-!
# Spherical completeness of the bounded-sequence field

A nested family of balls reduces to a sequence with radii approaching their infimum,
which may be positive. A diagonal choice of representatives gives a point in the
intersection.
-/

noncomputable section
namespace LeanK6.Ultra

open Filter Topology
open scoped NNReal

/-- Each finite test eventually holds. A diagonal choice satisfies a
test of diverging order, without countable completeness of the filter. -/
theorem diagonal (P : ℕ → ℕ → Prop) (hp : ∀ n, ∀ᶠ j in U, P n j) :
    ∃ m : ℕ → ℕ, Tendsto m U atTop ∧ ∀ᶠ j in U, P (m j) j := by
  classical
  let m (j : ℕ) := Nat.findGreatest (fun n => P n j) j
  refine ⟨m, tendsto_atTop.mpr ?_, ?_⟩
  · intro n
    filter_upwards [hp n, (eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop] with j hj hn
    exact Nat.le_findGreatest (P := fun m => P m j) hn hj
  · filter_upwards [hp 0] with j hj
    exact Nat.findGreatest_spec (P := fun n => P n j) (Nat.zero_le j) hj

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem limit_difference (x y : bounded K) :
    Tendsto (fun j => ‖x.val j - y.val j‖₊) U (𝓝 (value K (reduce K x - reduce K y))) := by
  rw [← map_sub]
  exact tendsto_value (x-y)

/-- Countable descending balls. The diagonal representative is bounded
because it eventually approximates the first ball. No hypothesis that the
radii converge to zero is made. -/
theorem descending_balls (x : ℕ → Extension K) (r : ℕ → ℝ≥0)
    (h : ∀ i n, i ≤ n → value K (x n - x i) ≤ r i) :
    ∃ y : Extension K, ∀ i, value K (y - x i) ≤ r i := by
  choose a ha using fun i => reduce_surjective K (x i)
  obtain ⟨δ, _, hδ, ht⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ≥0) < 1)
  let P (n j : ℕ) := ∀ i ∈ Finset.range (n+1),
    ‖(a n).val j - (a i).val j‖₊ ≤ r i + δ n
  have hp : ∀ n, ∀ᶠ j in U, P n j := by
    intro n
    apply (Finset.range (n+1)).eventually_all.mpr
    intro i hi
    have hf := limit_difference (a n) (a i)
    rw [ha, ha] at hf
    have hd := (h i n (Finset.mem_range_succ_iff.mp hi)).trans_lt
      (lt_add_of_pos_right _ (hδ n).1)
    exact (hf.eventually_lt_const hd).mono fun _ hj => hj.le
  obtain ⟨m, hm, hmP⟩ := diagonal P hp
  let y (j : ℕ) := (a (m j)).val j
  have hay (i : ℕ) :
      ∀ᶠ j in U, ‖y j - (a i).val j‖₊ ≤ r i + δ (m j) := by
    filter_upwards [hmP, tendsto_atTop.mp hm i] with j hj hij
    exact hj i (Finset.mem_range_succ_iff.mpr hij)
  have hy : y ∈ bounded K := by
    obtain ⟨b, hb⟩ := eventually_bounded (a 0)
    refine ⟨max (r 0 + 1) b, ?_⟩
    filter_upwards [hb, hay 0] with j hj hj'
    have he := IsUltrametricDist.nnNorm_add_le_max (y j - (a 0).val j) ((a 0).val j)
    rw [sub_add_cancel] at he
    exact he.trans (max_le_max (hj'.trans (add_le_add_right (hδ (m j)).2.le _)) hj)
  let b : bounded K := ⟨y, hy⟩
  refine ⟨reduce K b, fun i => ?_⟩
  rw [← ha i]
  have hf := (tendsto_const_nhds (x := r i)).add (ht.comp hm)
  rw [add_zero] at hf
  exact le_of_tendsto_of_tendsto (limit_difference b (a i)) hf (hay i)

/-- Spherical completeness in the pairwise-center form. This implies the
intersection statement for every nested family of closed balls, including
uncountable families and any family containing a radius-zero ball. -/
theorem spherical {I : Type*} (x : I → Extension K) (r : I → ℝ≥0)
    (h : ∀ i j, value K (x i - x j) ≤ max (r i) (r j)) :
    ∃ y : Extension K, ∀ i, value K (y - x i) ≤ r i := by
  cases isEmpty_or_nonempty I with
  | inl hI => exact ⟨0, fun i => isEmptyElim i⟩
  | inr hI =>
    obtain ⟨b, hb, ht, hm⟩ := exists_seq_tendsto_sInf
      (Set.range_nonempty r) (OrderBot.bddBelow (Set.range r))
    choose j hj using hm
    have hseq (i n : ℕ) (hin : i ≤ n) : value K (x (j n) - x (j i)) ≤ b i := by
      apply (h (j n) (j i)).trans
      rw [hj, hj]
      exact max_le (hb hin) le_rfl
    obtain ⟨y, hy⟩ := descending_balls (fun n => x (j n)) b hseq
    refine ⟨y, fun i => ?_⟩
    have hs := csInf_le (OrderBot.bddBelow (Set.range r)) (Set.mem_range_self i)
    have hh := ht.max (tendsto_const_nhds (x := r i))
    rw [max_eq_right hs] at hh
    apply ge_of_tendsto hh
    refine Eventually.of_forall fun n => ?_
    have hl := (value K).map_add (y - x (j n)) (x (j n) - x i)
    rw [sub_add_sub_cancel] at hl
    refine hl.trans (max_le ((hy n).trans (le_max_left _ _)) ?_)
    simpa only [hj] using h (j n) i

/-- Spherical completeness for arbitrary chains of closed balls ordered by inclusion. -/
theorem nested_closed_balls {I : Type*} (x : I → Extension K) (r : I → ℝ≥0)
    (h : ∀ i j, {y | value K (y - x i) ≤ r i} ⊆ {y | value K (y - x j) ≤ r j} ∨
      {y | value K (y - x j) ≤ r j} ⊆ {y | value K (y - x i) ≤ r i}) :
    ∃ y : Extension K, ∀ i, value K (y - x i) ≤ r i := by
  apply spherical
  intro i j
  have hm (k : I) : x k ∈ {y | value K (y - x k) ≤ r k} := by
    simp
  rcases h i j with h₁ | h₂
  · exact (show value K (x i - x j) ≤ r j from h₁ (hm i)).trans (le_max_right _ _)
  · rw [← neg_sub, Valuation.map_neg]
    exact (show value K (x j - x i) ≤ r i from h₂ (hm j)).trans (le_max_left _ _)

end LeanK6.Ultra
