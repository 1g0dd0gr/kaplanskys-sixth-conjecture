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

public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

public section

/-!
# Existence and finiteness of the tensor-power limit (§6.1)

Take `u n = b(f^{⊗n})`, `v n = b(g^{⊗n})`, where g pairs nontrivially
with f. The trace gives the common linear bound. Only the lower estimate
for the tensor product is used here, before the argument reordering factors.
-/

namespace LeanK6.Power
noncomputable section
open Filter Topology
variable {u v : ℕ → ℝ} {C t : ℝ}

/-- The adjusted tensor-power coordinates are superadditive. -/
@[expose] def LowerPowers (u : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ m n, u m + u n ≤ C + u (m + n)

theorem LowerPowers.repeat_one (h : LowerPowers u C) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * (u 1 - C) + C ≤ u n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      have a := ih (Nat.succ_pos _)
      have b := h n.succ 1
      rw [Nat.cast_succ n.succ]
      linarith

theorem LowerPowers.adjusted (h : LowerPowers u C) :
    Subadditive (fun n => C - u n) := by
  intro m n
  dsimp
  linarith only [h m n]

/-- Testing against g bounds the adjusted negative slopes below. -/
theorem LowerPowers.opposite (hv : LowerPowers v C)
    (ht : ∀ n : ℕ, u n + v n ≤ n * t + C) :
    BddBelow (Set.range fun n : ℕ => (C - u n) / n) := by
  refine ⟨min 0 (v 1 - C - t - |C|), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  apply (min_le_right _ _).trans
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := mul_le_mul_of_nonneg_right hn' (abs_nonneg C)
  linarith only [hv.repeat_one hn, ht n, h₁, neg_le_abs C]

/-- Fekete's lemma, with the additive error divided by n. -/
theorem LowerPowers.finite_limit (hu : LowerPowers u C) (hv : LowerPowers v C)
    (ht : ∀ n : ℕ, u n + v n ≤ n * t + C) :
    ∃ s : ℝ, Tendsto (fun n : ℕ => u n / n) atTop (𝓝 s) ∧
      ∀ n : ℕ, 0 < n → u n - C ≤ n * s := by
  have hb := hv.opposite ht
  have h := hu.adjusted
  refine ⟨-h.lim, ?_, ?_⟩
  · have lim := (tendsto_const_div_atTop_nhds_zero_nat C).sub (h.tendsto_lim hb)
    simp only [zero_sub] at lim
    apply lim.congr
    intro n
    rw [← sub_div, sub_sub_cancel]
  · intro n hn
    have he := (le_div_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mp
      (h.lim_le_div hb hn.ne')
    linarith

/-- Passing to limits in the trace estimate gives the upper bound in
terms of the opposite coordinate. -/
theorem trace_limits (hu : LowerPowers u C) (hv : LowerPowers v C)
    (ht : ∀ n : ℕ, u n + v n ≤ n * t + C) :
    ∃ a b : ℝ, Tendsto (fun n : ℕ => u n / n) atTop (𝓝 a) ∧
      Tendsto (fun n : ℕ => v n / n) atTop (𝓝 b) ∧
      u 1 - C ≤ a ∧ v 1 - C ≤ b ∧ a + b ≤ t ∧ a ≤ (t - v 1) + C := by
  obtain ⟨a,ha,la⟩ := hu.finite_limit hv ht
  obtain ⟨b,hb,lb⟩ := hv.finite_limit hu (t := t) (by
    intro n
    rw [add_comm]
    exact ht n)
  have hu' : u 1 - C ≤ a := by simpa using la 1 Nat.one_pos
  have hv' : v 1 - C ≤ b := by simpa using lb 1 Nat.one_pos
  have hsum : a + b ≤ t := by
    have h₁ : Tendsto (fun n : ℕ => t + C / n) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).add (tendsto_const_div_atTop_nhds_zero_nat C)
    apply le_of_tendsto_of_tendsto (ha.add hb) h₁
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
    rw [← add_div, div_le_iff₀ np, add_mul, div_mul_cancel₀ _ np.ne', mul_comm t]
    exact ht n
  exact ⟨a,b,ha,hb,hu',hv',hsum,by linarith⟩
end
end LeanK6.Power
