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

public import LeanK6.LinkInvariants.Regularization.Arc
public import LeanK6.LinkInvariants.Framing.Regular

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Regularization
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} [NeZero n]
  {ε t : ℝ}

theorem curve_line (v : Fin n → E) (he : ε ∈ Icc (0 : ℝ) (1 / 4)) (k : ℤ)
    (ht : (n : ℝ) * t - k ∈ Icc ε (1 - ε)) :
    curve v ε t = blend (v (vertexIndex n k)) (v (vertexIndex n k + 1)) (n * t - k) := by
  rcases le_total (n * t - k) (1 / 2) with hl | hr
  · rw [curve_chart _ he k (abs_le.mpr ⟨by linarith [ht.1, he.1], by linarith⟩),
      patch_right _ _ he.1 ht.1]
  · rw [curve_chart _ he (k + 1) (by
      rw [Int.cast_add, Int.cast_one]
      exact abs_le.mpr ⟨by linarith, by linarith [ht.2, he.1]⟩),
      Int.cast_add, Int.cast_one, index_succ, patch_left _ _ he.1 (by linarith [ht.2]),
      add_sub_cancel_right, show 1 + (n * t - (k + 1)) = n * t - k by ring]

theorem curve_line_deriv (v : Fin n → E) (he : Width ε) (k : ℤ)
    (ht : (n : ℝ) * t - k ∈ Icc ε (1 - ε)) :
    deriv (curve v ε) t = velocity v (vertexIndex n k) := by
  rcases le_total (n * t - k) (1 / 2) with hl | hr
  · rw [curve_deriv_at _ he k (abs_lt.mpr ⟨by linarith [ht.1, he.1], by linarith⟩),
      phase_right he.1 ht.1, blend_one]
  · rw [curve_deriv_at _ he (k + 1) (by
      rw [Int.cast_add, Int.cast_one]
      exact abs_lt.mpr ⟨by linarith, by linarith [ht.2, he.1]⟩),
      Int.cast_add, Int.cast_one, index_succ, phase_left he.1 (by linarith [ht.2]),
      blend_zero, add_sub_cancel_right]

theorem curve_edge (v : Fin n → E) (he : Width ε) (k : Fin n)
    {r : ℝ} (hr : r ∈ Icc ε (1 - ε)) :
    curve v ε ((k.val + r) / n) = blend (v k) (v (k + 1)) r ∧
    deriv (curve v ε) ((k.val + r) / n) = velocity v k := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h : n * ((k.val + r) / n) - ((k.val : ℤ) : ℝ) = r := by
    rw [mul_div_cancel₀ _ hn, Int.cast_natCast, add_sub_cancel_left]
  have hs : n * ((k.val + r) / n) - ((k.val : ℤ) : ℝ) ∈ Icc ε (1 - ε) := h.symm ▸ hr
  rw [curve_line v ⟨he.1.le, he.2⟩ _ hs, curve_line_deriv v he _ hs, h, vertexIndex_coe]
  exact ⟨rfl, rfl⟩

@[simp] theorem curve_zero (v : Fin n → E) : curve v 0 = polygonFin v := by
  funext t
  have hs : n * t - ⌊(n : ℝ) * t⌋ ∈ Icc (0 : ℝ) (1 - 0) := by
    rw [sub_zero]
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  rw [curve_line v ⟨le_rfl, by norm_num⟩ _ hs]
  simp only [polygonFin, polygon, interpolate, repeatVertices, index_succ, Int.fract]

theorem curve_unchanged (v : Fin n → E) (he : Width ε) (ht : ε < |offset n t|) :
    curve v ε =ᶠ[𝓝 t] polygonFin v := by
  let k := center n t
  have hc : Continuous (fun s : ℝ => |n * s - k|) := by fun_prop
  have h : |(n : ℝ) * t - k| ∈ Ioo ε (3 / 4) :=
    ⟨ht, lt_of_le_of_lt (offset_bound n t) (by norm_num)⟩
  filter_upwards [(hc.tendsto t).eventually (Ioo_mem_nhds h.1 h.2)] with y hy
  obtain ⟨hl,hr⟩ := hy
  rw [← curve_zero, curve_chart _ ⟨he.1.le, he.2⟩ k hr.le,
    curve_chart _ ⟨le_rfl, by norm_num⟩ k hr.le]
  rcases lt_abs.mp hl with ha | ha
  · rw [patch_right _ _ he.1.le ha.le, patch_right _ _ le_rfl (he.1.trans ha).le]
  · rw [patch_left _ _ he.1.le (by linarith), patch_left _ _ le_rfl (by linarith [he.1])]

theorem regular_direction {v : Fin n → E3} (hv : ProjectedRegular v) (he : Width ε) :
    RegularDirection (deriv (curve v ε)) := by
  refine ⟨(curve_smooth _ he).continuous_deriv_one, periodic_derivative (periodic_curve _ _), ?_⟩
  intro t
  rw [curve_deriv _ he]
  exact blend_nonvertical (hv.corner _) _

end LeanK6.Divisibility.Regularization
