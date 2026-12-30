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

public import LeanK6.LinkInvariants.SmoothApproximation.Bounds

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.LinkApprox
open Set Function Filter Topology

variable {α : Type*} {l : Filter α} {n : α → ℕ} {s t u : α → ℝ} {x ε : ℝ}

theorem tendsto_mesh (hn : Tendsto n l atTop) :
    Tendsto (fun i => 1 / (n i : ℝ)) l (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat.comp hn

theorem tendsto_grid_cell (hn : Tendsto n l atTop) (ht : Tendsto t l (𝓝 x)) :
    Tendsto (fun i => grid (n i) (cell (n i) (t i))) l (𝓝 x) := by
  have hlo : Tendsto (fun i => t i - 1 / (n i : ℝ)) l (𝓝 x) := by
    simpa only [sub_zero] using ht.sub (tendsto_mesh hn)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo ht ?_ ?_
  · filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    have he := (mem_cell hi (t i)).2
    rw [grid_succ] at he
    exact sub_le_iff_le_add.mpr he
  · filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    exact (mem_cell hi (t i)).1

theorem tendsto_grid_succ_cell (hn : Tendsto n l atTop) (ht : Tendsto t l (𝓝 x)) :
    Tendsto (fun i => grid (n i) (cell (n i) (t i) + 1)) l (𝓝 x) := by
  simpa only [grid_succ, add_zero] using (tendsto_grid_cell hn ht).add (tendsto_mesh hn)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E} {v : α → ℤ → E} {a b : α → ℤ}

theorem tendsto_blend {y z : α → E} {p : E}
    (hy : Tendsto y l (𝓝 p)) (hz : Tendsto z l (𝓝 p))
    (hu : ∀ᶠ i in l, u i ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun i => blend (y i) (z i) (u i)) l (𝓝 p) := by
  have h₁ : IsBoundedUnder (· ≤ ·) l (norm ∘ u) := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    filter_upwards [hu] with i hi
    simpa only [comp_apply, Real.norm_eq_abs, abs_of_nonneg hi.1] using hi.2
  have h₂ : Tendsto (fun i => z i - y i) l (𝓝 0) := by
    simpa only [sub_self] using hz.sub hy
  have h := hy.add (h₁.smul_tendsto_zero h₂)
  rw [add_zero] at h
  refine h.congr fun i => ?_
  unfold blend
  module

omit [NormedSpace ℝ E] in
theorem tendsto_vertex (hf : ContinuousAt f x) (hn : Tendsto n l atTop)
    (hv : ∀ᶠ i in l, Nearby f (n i) (v i))
    (ha : Tendsto (fun i => grid (n i) (a i)) l (𝓝 x)) :
    Tendsto (fun i => v i (a i)) l (𝓝 (f x)) := by
  have hm : Tendsto (fun i => (1 / (n i : ℝ)) ^ 2) l (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using (tendsto_mesh hn).pow 2
  have he : Tendsto (fun i => v i (a i) - f (grid (n i) (a i))) l (𝓝 0) :=
    squeeze_zero_norm' (hv.mono fun i hi => hi (a i)) hm
  simpa only [zero_add, sub_add_cancel, comp_apply] using he.add (hf.tendsto.comp ha)

theorem tendsto_polygon (hf : ContinuousAt f x) (hn : Tendsto n l atTop)
    (hv : ∀ᶠ i in l, Nearby f (n i) (v i)) (ht : Tendsto t l (𝓝 x)) :
    Tendsto (fun i => polygon (v i) (n i) (t i)) l (𝓝 (f x)) := by
  exact tendsto_blend (tendsto_vertex hf hn hv (tendsto_grid_cell hn ht))
    (tendsto_vertex hf hn hv (tendsto_grid_succ_cell hn ht))
    (u := fun i => Int.fract ((n i : ℝ) * t i))
    (Eventually.of_forall fun _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)

theorem tendsto_deformTo (hf : ContinuousAt f x) (hn : Tendsto n l atTop)
    (hv : ∀ᶠ i in l, Nearby f (n i) (v i)) (hu : ∀ᶠ i in l, u i ∈ Icc (0 : ℝ) 1)
    (ht : Tendsto t l (𝓝 x)) :
    Tendsto (fun i => deformTo f (n i) (v i) (u i) (t i)) l (𝓝 (f x)) :=
  tendsto_blend (hf.tendsto.comp ht) (tendsto_polygon hf hn hv ht) hu

theorem eventually_curve_bound (hf : ContDiff ℝ 1 f) (hs : Tendsto s l (𝓝 x))
    (ht : Tendsto t l (𝓝 x)) (he : 0 < ε) :
    ∀ᶠ i in l, s i ≤ t i → SlopeBound (deriv f x) ε (s i) (t i) (f (s i)) (f (t i)) := by
  have hd : HasStrictDerivAt f (deriv f x) x := hf.hasStrictDerivAt one_ne_zero
  have h := (ht.prodMk_nhds hs).eventually (hd.hasStrictFDerivAt.isLittleO.def he)
  filter_upwards [h] with i hi hst
  change ‖f (t i) - f (s i) - (t i - s i) • deriv f x‖ ≤ ε * ‖t i - s i‖ at hi
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at hi
  exact hi

theorem eventually_vertex_bound (hf : ContDiff ℝ 1 f) (hn : Tendsto n l atTop)
    (hv : ∀ᶠ i in l, Nearby f (n i) (v i))
    (ha : Tendsto (fun i => grid (n i) (a i)) l (𝓝 x))
    (hb : Tendsto (fun i => grid (n i) (b i)) l (𝓝 x)) (he : 0 < ε) :
    ∀ᶠ i in l, a i ≤ b i → SlopeBound (deriv f x) ε
      (grid (n i) (a i)) (grid (n i) (b i)) (v i (a i)) (v i (b i)) := by
  have hm := (tendsto_mesh hn).eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))
  filter_upwards [eventually_curve_bound hf ha hb (half_pos he), hv, hm] with i hi hvi hmi hab
  rcases hab.eq_or_lt with hab | hab
  · rw [hab]
    exact SlopeBound.refl _ _ _ _
  · exact (hi (grid_mono _ hab.le)).perturb (hvi _) (hvi _) (by positivity)
      (grid_spacing _ hab) (by change 1 / (n i : ℝ) < ε / 4 at hmi; linarith)

theorem eventually_deformTo_bound (hf : ContDiff ℝ 1 f) (hn : Tendsto n l atTop)
    (hv : ∀ᶠ i in l, Nearby f (n i) (v i)) (hu : ∀ᶠ i in l, u i ∈ Icc (0 : ℝ) 1)
    (hs : Tendsto s l (𝓝 x)) (ht : Tendsto t l (𝓝 x)) (he : 0 < ε) :
    ∀ᶠ i in l, s i ≤ t i → SlopeBound (deriv f x) ε (s i) (t i)
      (deformTo f (n i) (v i) (u i) (s i)) (deformTo f (n i) (v i) (u i) (t i)) := by
  have sl := tendsto_grid_cell hn hs
  have sr := tendsto_grid_succ_cell hn hs
  have tl := tendsto_grid_cell hn ht
  have tr := tendsto_grid_succ_cell hn ht
  filter_upwards [hn.eventually (eventually_gt_atTop 0), hu, eventually_curve_bound hf hs ht he,
    eventually_vertex_bound hf hn hv sl sr he, eventually_vertex_bound hf hn hv tl tr he,
    eventually_vertex_bound hf hn hv sr tl he] with i hi hui hfi hsi hti hgap hst
  exact (hfi hst).combine
    (SlopeBound.polygon_of_cells hi hst (hsi (by omega)) (hti (by omega)) hgap) hui

theorem tendsto_deformTo_slope (hf : ContDiff ℝ 1 f) (hn : Tendsto n l atTop)
    (hv : ∀ᶠ i in l, Nearby f (n i) (v i)) (hu : ∀ᶠ i in l, u i ∈ Icc (0 : ℝ) 1)
    (hs : Tendsto s l (𝓝 x)) (ht : Tendsto t l (𝓝 x)) (hne : ∀ᶠ i in l, s i ≠ t i) :
    Tendsto (fun i => slope (deformTo f (n i) (v i) (u i)) (s i) (t i))
      l (𝓝 (deriv f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [eventually_deformTo_bound hf hn hv hu hs ht (half_pos he),
    eventually_deformTo_bound hf hn hv hu ht hs (half_pos he), hne] with i hi hj hij
  apply lt_of_le_of_lt _ (half_lt_self he)
  rcases lt_or_gt_of_ne hij with hl | hg
  · exact SlopeBound.dist_slope hl (hi hl.le)
  · rw [slope_comm]
    exact SlopeBound.dist_slope hg (hj hg.le)

end LeanK6.Divisibility.LinkApprox
