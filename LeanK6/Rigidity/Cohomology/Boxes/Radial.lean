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

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.PeriodMaps.Sphere.Geo.Steps

/-- Starting at the constant map to `a`, exhaust a bounded convex open set by continuous
maps with relatively compact image in the set, eventually fixing a neighborhood of each point. -/
theorem exhaustion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Set E} (ho : IsOpen Ω) (hv : Convex ℝ Ω)
    (b : Bornology.IsBounded Ω) {a : E} (ha : a ∈ Ω) :
    ∃ T : ℕ → E → E, (∀ x, T 0 x = a) ∧ (∀ n, ContinuousOn (T n) Ω) ∧
      (∀ n, ∃ C : Set E, IsCompact C ∧ C ⊆ Ω ∧ Set.MapsTo (T n) Ω C) ∧
      (∀ x ∈ Ω, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
        ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ U, T n y = y) := by
  -- Distance to the complement is positive exactly on Ω. For Ω = univ use 1 instead,
  -- since infDist to the empty set is zero. This also covers the zero-dimensional case.
  obtain ⟨d, hd, hnn, hpos⟩ : ∃ d : E → ℝ, Continuous d ∧ (∀ x, 0 ≤ d x) ∧
      (∀ x, x ∈ Ω ↔ 0 < d x) := by
    by_cases hu : Ω = Set.univ
    · exact ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, by simp [hu]⟩
    refine ⟨fun x => Metric.infDist x Ωᶜ, Metric.continuous_infDist_pt _,
      fun _ => Metric.infDist_nonneg, ?_⟩
    intro x
    simpa only [Set.mem_compl_iff, not_not] using
      ho.isClosed_compl.notMem_iff_infDist_pos (x := x) (Set.nonempty_compl.mpr hu)
  let t (n : ℕ) (x : E) := min ((n : ℝ) * d x) 1
  let T (n : ℕ) (x : E) := a + t n x • (x - a)
  have hT (n : ℕ) : Continuous (T n) := by
    have ht : Continuous (t n) := (continuous_const.mul hd).min continuous_const
    exact continuous_const.add (ht.smul (continuous_id.sub continuous_const))
  refine ⟨T, ?_, fun n => (hT n).continuousOn, ?_, ?_⟩
  · intro x
    simp [T, t]
  · intro n
    -- The entire boundary goes to a, so the image of the compact closure lies in Ω.
    refine ⟨T n '' closure Ω, b.isCompact_closure.image (hT n), ?_,
      fun x hx => ⟨x, subset_closure hx, rfl⟩⟩
    rintro _ ⟨x, _, rfl⟩
    by_cases hx : x ∈ Ω
    · exact hv.add_smul_sub_mem ha hx
        ⟨le_min (mul_nonneg (Nat.cast_nonneg n) (hnn x)) zero_le_one, min_le_right _ _⟩
    · have hz : d x = 0 := le_antisymm (le_of_not_gt (mt (hpos x).mpr hx)) (hnn x)
      simpa [T, t, hz] using ha
  · intro x hx
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / d x)
    -- The same cutoff works throughout this strict superlevel set for every n ≥ N.
    refine ⟨{y | 1 < (N : ℝ) * d y}, isOpen_lt continuous_const (continuous_const.mul hd),
      (div_lt_iff₀ ((hpos x).mp hx)).mp hN, N, ?_⟩
    intro n hn y hy
    have ht : t n y = 1 := min_eq_right <| (le_of_lt hy).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (hnn y))
    unfold T
    rw [ht, one_smul, add_comm, sub_add_cancel]

end LeanK6.PeriodMaps.Sphere.Geo.Steps
