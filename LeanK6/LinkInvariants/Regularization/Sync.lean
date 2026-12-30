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
public import LeanK6.LinkInvariants.Framing.Pause

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Regularization
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function Filter Topology

def progress (ε r : ℝ) := -ε + 2 * ε * cornerTime r + (1 - 2 * ε) * edgeTime r

def sync (n : ℕ) (ε t : ℝ) : ℝ :=
  ((cell n t : ℝ) + progress ε (Int.fract (n * t))) / n

@[simp] theorem sync_zero (n : ℕ) (t : ℝ) : sync n 0 t = pause n t := by
  simp [sync, pause, progress]

theorem continuous_sync (n : ℕ) : Continuous (uncurry (sync n)) := by
  let d (p : ℝ × ℝ) (x : ℝ) := progress p.1 x - x
  have hd : Continuous (uncurry d) := by
    unfold uncurry d progress cornerTime edgeTime
    fun_prop
  have hc := hd.continuousOn.comp_fract (f := d)
    (s := fun p : ℝ × ℝ => n * p.2) (by fun_prop) (by intro p; simp [d, progress])
  have he : uncurry (sync n) =
      (fun p : ℝ × ℝ => (n * p.2 + d p (Int.fract (n * p.2))) / (n : ℝ)) := by
    funext p
    unfold uncurry sync d cell
    congr 1
    linarith only [Int.fract_add_floor (n * p.2)]
  rw [he]
  exact ((continuous_const.mul continuous_snd).add hc).div_const _

theorem continuous_sync_right (n : ℕ) (ε : ℝ) : Continuous (sync n ε) :=
  (continuous_sync n).comp ((continuous_const (y := ε)).prodMk continuous_id)

variable {n : ℕ} [NeZero n] {ε r t : ℝ}

theorem sync_add_one (n : ℕ) [NeZero n] (ε t : ℝ) :
    sync n ε (t + 1) = sync n ε t + 1 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have he : n * (t + 1) = n * t + ((n : ℤ) : ℝ) := by
    rw [mul_add, mul_one, Int.cast_natCast]
  unfold sync cell
  rw [he, Int.floor_add_intCast, Int.fract_add_intCast, Int.cast_add, Int.cast_natCast,
    add_right_comm, add_div, div_self hn]

theorem surjective_sync (n : ℕ) [NeZero n] (ε : ℝ) : Surjective (sync n ε) := by
  have hp : Periodic (fun s => sync n ε s - s) 1 := by
    intro s
    simp only [sync_add_one]
    ring
  intro y
  let k := ⌊y - sync n ε 0⌋
  have h := periodic_add_int hp 0 k
  rw [zero_add, sub_zero] at h
  have h₁ : sync n ε k ≤ y := by linarith only [h, show (k : ℝ) ≤ _ from Int.floor_le _]
  have h₂ : y ≤ sync n ε (k + 1) := by
    rw [sync_add_one]
    linarith only [h, show y - sync n ε 0 < k + 1 from Int.lt_floor_add_one _]
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show (k : ℝ) ≤ k + 1 by linarith)
    (continuous_sync_right n ε).continuousOn (show y ∈ Icc _ _ from ⟨h₁,h₂⟩)
  exact ⟨t,ht⟩

theorem periodic_sync {E : Type*} {f : ℝ → E} (hf : Periodic f 1) (n : ℕ) [NeZero n] (ε : ℝ) :
    Periodic (f ∘ sync n ε) 1 := by
  intro t
  rw [comp_apply, sync_add_one, hf, comp_apply]

theorem sync_cell (n : ℕ) [NeZero n] (ε t : ℝ) :
    n * sync n ε t - cell n t = progress ε (Int.fract (n * t)) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [sync, mul_div_cancel₀ _ hn, add_sub_cancel_left]

theorem progress_corner (he : Width ε) (hr : r ∈ Icc (0 : ℝ) (1 / 2)) :
    |progress ε r| ≤ ε ∧ phase ε (progress ε r) = cornerTime r := by
  have h₀ : edgeTime r = 0 := max_eq_left (by linarith [hr.2])
  have hc := cornerTime_maps (show r ∈ Icc (0 : ℝ) 1 from ⟨hr.1,by linarith [hr.2]⟩)
  have h : |progress ε r| ≤ ε := by
    rw [progress, h₀, mul_zero, add_zero, abs_le]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (by linarith [he.1]) hc.1),
      by nlinarith [mul_nonneg he.1.le (sub_nonneg.mpr hc.2)]⟩
  refine ⟨h, ?_⟩
  rw [phase_middle he.1 h, progress, h₀, mul_zero, add_zero]
  have he' := he.1
  field_simp
  ring

theorem progress_edge (he : Width ε) (hr : r ∈ Icc (1 / 2 : ℝ) 1) :
    progress ε r ∈ Icc ε (1 - ε) ∧ cornerTime r = 1 := by
  have h₀ : cornerTime r = 1 := min_eq_left (by linarith [hr.1])
  have hc := edgeTime_maps (show r ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hr.1],hr.2⟩)
  have he' : 0 ≤ 1 - 2 * ε := by linarith [he.2]
  refine ⟨?_,h₀⟩
  rw [progress,h₀]
  exact ⟨by linarith [mul_nonneg he' hc.1],
    by nlinarith [mul_nonneg he' (sub_nonneg.mpr hc.2)]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem deriv_sync (v : Fin n → E) (he : Width ε) (t : ℝ) :
    deriv (curve v ε) (sync n ε t) = roundedDirection v t := by
  rw [roundedDirection_cell, index_pred]
  rcases le_total (Int.fract (n * t)) (1 / 2) with hl | hr
  · obtain ⟨hb,hp⟩ := progress_corner he ⟨Int.fract_nonneg _, hl⟩
    have ht : |n * sync n ε t - cell n t| < 3 / 4 := by
      rw [sync_cell]
      linarith [he.2]
    rw [curve_deriv_at _ he _ ht, sync_cell, hp]
  · obtain ⟨hb,hp⟩ := progress_edge he ⟨hr, (Int.fract_lt_one _).le⟩
    rw [curve_line_deriv _ he (cell n t) (by rwa [sync_cell]), hp, blend_one]

theorem curve_limit (v : Fin n → E) {α : Type*} {l : Filter α} {a z : α → ℝ}
    (ha : Tendsto a l (𝓝 0)) (hw : ∀ᶠ m in l, Width (a m)) (hz : Tendsto z l (𝓝 t)) :
    Tendsto (fun m => curve v (a m) (z m)) l (𝓝 (polygonFin v t)) := by
  let k := center n t
  have hx := (hz.const_mul (n : ℝ)).sub_const (k : ℝ)
  have hp := patch_limit v (vertexIndex n k) ha (hw.mono fun _ h => h.1.le) hx
  have ht : |n * t - k| < 3 / 4 := lt_of_le_of_lt (offset_bound n t) (by norm_num)
  rw [← curve_zero, curve_chart v ⟨le_rfl,by norm_num⟩ k ht.le]
  apply hp.congr'
  filter_upwards [hw, hx.abs.eventually (Iio_mem_nhds ht)] with m hm h
  exact (curve_chart v ⟨hm.1.le,hm.2⟩ k (le_of_lt h)).symm

theorem sync_limit (v : Fin n → E) {α : Type*} {l : Filter α} {a z : α → ℝ}
    (ha : Tendsto a l (𝓝 0)) (hw : ∀ᶠ m in l, Width (a m)) (hz : Tendsto z l (𝓝 t)) :
    Tendsto (fun m => curve v (a m) (sync n (a m) (z m))) l (𝓝 (roundedField v t)) := by
  rw [roundedField_pause, ← sync_zero]
  exact curve_limit v ha hw (((continuous_sync n).tendsto _).comp (ha.prodMk_nhds hz))

end LeanK6.Divisibility.Regularization
