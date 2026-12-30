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

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! The polynomial factor in the commutant dimension disappears on taking
asymptotic roots. -/
namespace LeanK6.ColoredSpheres.Orbit
open Filter Topology

theorem growth_bound {n d t : ℕ}
    (h : ∀ m : ℕ, (n ^ m) ^ 2 ≤ (d ^ m) ^ 2 * (m + 1) ^ t) : n ≤ d := by
  by_contra! hd
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le d) hd
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let r := (d : ℝ) ^ 2 / (n : ℝ) ^ 2
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r < 1 := by
    apply (div_lt_one (by positivity : 0 < (n : ℝ) ^ 2)).mpr
    exact_mod_cast Nat.pow_lt_pow_left hd (by decide : (2 : ℕ) ≠ 0)
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one t hr hr').const_mul ((2 : ℝ) ^ t)
  have small := lim.eventually (gt_mem_nhds (show (2 : ℝ) ^ t * 0 < 1 by simp))
  obtain ⟨m, hm, ht⟩ := ((Filter.eventually_ge_atTop 1).and small).exists
  have hnat : (n ^ 2) ^ m ≤ 2 ^ t * (m ^ t * (d ^ 2) ^ m) := by
    calc
      (n ^ 2) ^ m = (n ^ m) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (d ^ m) ^ 2 * (m + 1) ^ t := h m
      _ ≤ (d ^ m) ^ 2 * (2 * m) ^ t :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 2 ^ t * (m ^ t * (d ^ 2) ^ m) := by
        rw [mul_pow, ← pow_mul, ← pow_mul d, Nat.mul_comm m 2]
        ring
  have hrn : ((n : ℝ) ^ 2) ^ m ≤ 2 ^ t * ((m : ℝ) ^ t * ((d : ℝ) ^ 2) ^ m) := by
    exact_mod_cast hnat
  apply (not_le_of_gt ht)
  change 1 ≤ (2 : ℝ) ^ t * ((m : ℝ) ^ t * r ^ m)
  unfold r
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc]
  exact (one_le_div (by positivity)).mpr hrn

end LeanK6.ColoredSpheres.Orbit
