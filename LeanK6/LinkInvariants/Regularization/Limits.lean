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

public import LeanK6.LinkInvariants.Regularization.Edges
public import LeanK6.LinkInvariants.AmbientIsotopy.Relative
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Regularization
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E} {x : ℝ}

section Limits

variable {α : Type*} {l : Filter α} {n : α → ℕ} [∀ i, NeZero (n i)]
  {v : ∀ i, Fin (n i) → E} {t a : α → ℝ}

theorem tendsto_grid_center (hn : Tendsto n l atTop) (ht : Tendsto t l (𝓝 x)) :
    Tendsto (fun i => grid (n i) (center (n i) (t i))) l (𝓝 x) := by
  have hz : Tendsto (fun i => t i - grid (n i) (center (n i) (t i))) l (𝓝 0) := by
    apply tendsto_of_le_mesh hn
    intro i
    have hi : 0 < (n i : ℝ) := by exact_mod_cast NeZero.pos (n i)
    rw [grid, sub_div' hi.ne', abs_div, abs_of_pos hi]
    apply div_le_div_of_nonneg_right _ hi.le
    rw [mul_comm]
    exact (offset_bound _ _).trans (by norm_num)
  simpa only [sub_sub_cancel, sub_zero] using ht.sub hz

omit [∀ i, NeZero (n i)] in
theorem tendsto_grid_before {k : α → ℤ} (hn : Tendsto n l atTop)
    (hk : Tendsto (fun i => grid (n i) (k i)) l (𝓝 x)) :
    Tendsto (fun i => grid (n i) (k i - 1)) l (𝓝 x) := by
  have he (m : ℕ) (k : ℤ) : grid m (k - 1) = grid m k - 1 / (m : ℝ) := by
    rw [eq_sub_iff_add_eq, ← grid_succ, sub_add_cancel]
  simpa only [he, sub_zero] using hk.sub (tendsto_mesh hn)

theorem tendsto_curve_deriv (hf : ContDiff ℝ 1 f) (hp : Periodic f 1) (hn : Tendsto n l atTop)
    (hv : ∀ i, NearbyFin f (v i)) (ha : ∀ i, Width (a i)) (ht : Tendsto t l (𝓝 x)) :
    Tendsto (fun i => deriv (curve (v i) (a i)) (t i)) l (𝓝 (deriv f x)) := by
  have hg := tendsto_grid_center hn ht
  simp only [curve_deriv _ (ha _), ← index_pred]
  exact tendsto_blend (tendsto_velocity hf hp hn hv (tendsto_grid_before hn hg))
    (tendsto_velocity hf hp hn hv hg)
    (u := fun i => phase (a i) (offset (n i) (t i)))
    (Eventually.of_forall fun i => phase_mem (ha i).1 _)

theorem tendsto_curve (hf : ContinuousAt f x) (hp : Periodic f 1) (hn : Tendsto n l atTop)
    (hv : ∀ i, NearbyFin f (v i)) (ha : ∀ i, Width (a i)) (ht : Tendsto t l (𝓝 x)) :
    Tendsto (fun i => curve (v i) (a i) (t i)) l (𝓝 (f x)) := by
  let k i := center (n i) (t i)
  let r i := offset (n i) (t i)
  have hg : Tendsto (fun i => grid (n i) (k i)) l (𝓝 x) := tendsto_grid_center hn ht
  have hg' : Tendsto (fun i => grid (n i) (k i + 1)) l (𝓝 x) := by
    simpa only [grid_succ, add_zero] using hg.add (tendsto_mesh hn)
  have hw := Eventually.of_forall (f := l) fun i => (hv i).nearby hp
  have hl := tendsto_vertex hf hn hw (tendsto_grid_before hn hg)
  have hc := tendsto_vertex hf hn hw hg
  have hr := tendsto_vertex hf hn hw hg'
  have h₁ : IsBoundedUnder (· ≤ ·) l (norm ∘ r) := by
    apply isBoundedUnder_of_eventually_le (a := 1 / 2)
    exact Eventually.of_forall fun i => (Real.norm_eq_abs _).trans_le (offset_bound _ _)
  have h₂ : IsBoundedUnder (· ≤ ·) l (norm ∘ (fun i => shoulder (a i) (r i))) := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    refine Eventually.of_forall fun i => ?_
    rw [comp_apply, Real.norm_eq_abs, abs_le]
    have hb := abs_le.mp (shoulder_error (ha i).1.le (r i))
    have hd : max (r i) 0 ≤ 1 / 2 := max_le (abs_le.mp (offset_bound _ _)).2 (by norm_num)
    constructor <;> linarith [hb.1, hb.2, (ha i).2, le_max_right (r i) 0]
  have hd := hc.sub hl
  have hd' := (hr.sub hc).sub hd
  rw [sub_self] at hd
  rw [sub_self] at hd'
  have hi := (hc.add (h₁.smul_tendsto_zero hd)).add (h₂.smul_tendsto_zero hd')
  simpa only [curve, patch, edgeVector, repeatVertices, index_succ, index_pred, sub_add_cancel,
    k, r, add_zero] using hi

end Limits

theorem slopeBound_of_deriv {g : ℝ → E} {s t ε : ℝ} {d : E}
    (hg : Differentiable ℝ g) (hst : s ≤ t)
    (hb : ∀ y ∈ Icc s t, ‖deriv g y - d‖ ≤ ε) :
    SlopeBound d ε s t (g s) (g t) := by
  let F (y : ℝ) := g y - y • d
  have hF (y : ℝ) : HasDerivAt F (deriv g y - d) y := by
    simpa only [one_smul] using
      (hg y).hasDerivAt.fun_sub ((hasDerivAt_id' y).smul_const d)
  have h := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hF y).hasDerivWithinAt) hb (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at h
  rw [SlopeBound, sub_smul, ← sub_sub_sub_comm]
  exact h

variable {n : ℕ → ℕ} [∀ i, NeZero (n i)] {v : ∀ i, Fin (n i) → E} {s t a : ℕ → ℝ}

theorem eventually_deriv_bound (hf : ContDiff ℝ 1 f) (hp : Periodic f 1)
    (hn : Tendsto n atTop atTop) (hv : ∀ i, NearbyFin f (v i)) (ha : ∀ i, Width (a i))
    (hs : Tendsto s atTop (𝓝 x)) (ht : Tendsto t atTop (𝓝 x)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y ∈ Icc (s i) (t i), ‖deriv (curve (v i) (a i)) y - deriv f x‖ ≤ ε := by
  by_contra bad
  obtain ⟨φ,hφ,hb⟩ := frequently_iff_seq_forall.mp (not_eventually.mp bad)
  simp only [not_forall, not_le] at hb
  choose y hy hy' using hb
  have hlim : Tendsto y atTop (𝓝 x) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (hs.comp hφ) (ht.comp hφ)
      (fun i => (hy i).1) (fun i => (hy i).2)
  let _ : ∀ i, NeZero ((n ∘ φ) i) := fun i => inferInstanceAs (NeZero (n (φ i)))
  have hd := tendsto_curve_deriv hf hp (hn.comp hφ) (fun i => hv (φ i)) (fun i => ha (φ i)) hlim
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hd ε he).exists
  rw [dist_eq_norm] at hi
  exact (hy' i).not_ge hi.le

theorem tendsto_slope (hf : ContDiff ℝ 1 f) (hp : Periodic f 1)
    (hn : Tendsto n atTop atTop) (hv : ∀ i, NearbyFin f (v i)) (ha : ∀ i, Width (a i))
    (hs : Tendsto s atTop (𝓝 x)) (ht : Tendsto t atTop (𝓝 x)) :
    Tendsto (fun i => Ambient.secantSlope (curve (v i) (a i)) (deriv f x) (s i) (t i))
      atTop (𝓝 (deriv f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [eventually_deriv_bound hf hp hn hv ha hs ht (half_pos he),
    eventually_deriv_bound hf hp hn hv ha ht hs (half_pos he)] with i hi hj
  have hg := (curve_smooth (v i) (ha i)).differentiable one_ne_zero
  unfold Ambient.secantSlope
  split
  · rwa [dist_self]
  · rename_i hne
    apply lt_of_le_of_lt _ (half_lt_self he)
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact SlopeBound.dist_slope hl (slopeBound_of_deriv hg hl.le hi)
    · rw [slope_comm]
      exact SlopeBound.dist_slope hl (slopeBound_of_deriv hg hl.le hj)

end LeanK6.Divisibility.Regularization
