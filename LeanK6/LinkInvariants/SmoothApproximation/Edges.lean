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

public import LeanK6.LinkInvariants.SmoothApproximation.Framing

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.LinkApprox
open Set Function Filter Topology

theorem exists_near_edge {s δ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hd : 0 < δ) (a : ℝ) :
    ∃ t ∈ Icc (0 : ℝ) 1, t ≠ s ∧ |(t - s) * a| ≤ δ := by
  have hc : Continuous (fun t : ℝ => |(t - s) * a|) := by fun_prop
  have hp : |(s - s) * a| < δ := by simpa only [sub_self, zero_mul, abs_zero]
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    ((hc.tendsto s).eventually_lt_const hp)
  rcases hs.1.eq_or_lt with hs₀ | hs₀
  · obtain ⟨t, ht, ht'⟩ := exists_between (lt_min zero_lt_one hr)
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp ht'
    refine ⟨t, ⟨ht.le, h₁.le⟩, by linarith, (h ?_).le⟩
    rw [← hs₀, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact h₂
  · obtain ⟨t, ht, ht'⟩ := exists_between (max_lt hs₀ (sub_lt_self s hr))
    obtain ⟨h₁, h₂⟩ := max_lt_iff.mp ht
    refine ⟨t, ⟨h₁.le, ht'.le.trans hs.2⟩, ht'.ne, (h ?_).le⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht')]
    linarith

variable {C E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} [NeZero n] {v w : C → Fin n → E} {δ : ℝ}

theorem polygonFin_edge_ne (h : Embedded (fun i => polygonFin (v i))) (i : C) (k : Fin n) :
    v i (k + 1) ≠ v i k := by
  intro he
  have hc := polygonFin_edge_injective h (i := i) (j := i) (k := k) (l := k)
    (s := 0) (t := 1 / 2) ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩
    (by rw [he, blend_self, blend_self])
  norm_num at hc

theorem polygonFin_transverse
    (h : RibbonEmbedded (fun i => polygonFin (v i)) (fun i => polygonFin (w i)) δ)
    (hd : 0 < δ) (i : C) (k : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![v i (k + 1) - v i k, blend (w i k) (w i (k + 1)) s] := by
  have hw := h.vector_ne hd i (((k.val : ℝ) + s) / n)
  rw [polygonFin_edge _ k hs] at hw
  refine linearIndependent_fin2.mpr ⟨hw, ?_⟩
  intro a he
  change a • blend (w i k) (w i (k + 1)) s = v i (k + 1) - v i k at he
  have ha : a ≠ 0 := by
    intro ha
    rw [ha, zero_smul] at he
    exact polygonFin_edge_ne (h.embedded hd.le) i k (sub_eq_zero.mp he.symm)
  obtain ⟨t, ht, hne, hδ⟩ := exists_near_edge hs hd a
  have heq := h i i (((k.val : ℝ) + s) / n) (((k.val : ℝ) + t) / n)
    ((t - s) * a) 0 hδ (by rw [abs_zero]; exact hd.le)
  have he' : (t - s) * a = 0 := by
    refine (heq ?_).2.2
    simp only [ribbon, zero_smul, add_zero]
    rw [polygonFin_edge _ k hs, polygonFin_edge _ k hs,
      polygonFin_edge _ k ht, mul_smul, he]
    unfold blend
    module
  exact mul_ne_zero (sub_ne_zero.mpr hne) ha he'

end LeanK6.Divisibility.LinkApprox
