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

public import LeanK6.LinkInvariants.Framing.Control
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Regularization
open Set Function Filter Topology

def Width (ε : ℝ) : Prop := 0 < ε ∧ ε ≤ 1 / 4

theorem eventually_width : ∀ᶠ ε : ℝ in 𝓝[>] 0, Width ε := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with ε he h
  exact ⟨he, le_of_lt h⟩

def posSq (x : ℝ) : ℝ := max x 0 ^ 2

theorem posSq_derivative (x : ℝ) : HasDerivAt posSq (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    simp [posSq, max_eq_right (le_of_lt hy)]
  · have hs : slope posSq 0 = (fun y => max y 0) := by
      funext y
      rw [slope_def_field]
      rcases le_or_gt y 0 with hy | hy
      · simp [posSq, max_eq_right hy]
      · simp [posSq, max_eq_left hy.le, sq, hy.ne']
    rw [hasDerivAt_iff_tendsto_slope, hs, max_self, mul_zero]
    simpa only [id_eq, max_self] using
      ((continuous_id.max (continuous_const (y := (0 : ℝ)))).continuousWithinAt
        (x := 0) (s := {0}ᶜ)).tendsto
  · rw [max_eq_left h.le]
    have hd : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      have hs := (hasDerivAt_id' x).pow 2
      norm_num at hs
      exact hs
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    simp [posSq, max_eq_left (le_of_lt hy)]

def shoulder (ε x : ℝ) : ℝ :=
  if ε = 0 then max x 0 else (posSq (x + ε) - posSq (x - ε)) / (4 * ε)

def phase (ε x : ℝ) : ℝ :=
  (max (x + ε) 0 - max (x - ε) 0) / (2 * ε)

variable {ε x : ℝ}

@[simp] theorem shoulder_zero (x : ℝ) : shoulder 0 x = max x 0 := by simp [shoulder]

theorem shoulder_left (he : 0 ≤ ε) (hx : x ≤ -ε) : shoulder ε x = 0 := by
  unfold shoulder
  split
  · exact max_eq_right (by linarith)
  · simp [posSq, max_eq_right (show x + ε ≤ 0 by linarith),
      max_eq_right (show x - ε ≤ 0 by linarith)]

theorem shoulder_right (he : 0 ≤ ε) (hx : ε ≤ x) : shoulder ε x = x := by
  unfold shoulder
  split
  · exact max_eq_left (by linarith)
  · rename_i h
    rw [posSq, posSq, max_eq_left (by linarith), max_eq_left (by linarith)]
    field_simp
    ring

theorem shoulder_middle (he : 0 < ε) (hx : |x| ≤ ε) :
    shoulder ε x = (x + ε) ^ 2 / (4 * ε) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  simp [shoulder, he.ne', posSq, max_eq_left (show 0 ≤ x + ε by linarith),
    max_eq_right (show x - ε ≤ 0 by linarith)]

theorem shoulder_error (he : 0 ≤ ε) (x : ℝ) : |shoulder ε x - max x 0| ≤ ε := by
  rcases he.eq_or_lt with rfl | he
  · simp
  by_cases h : |x| ≤ ε
  · rw [shoulder_middle he h, abs_le]
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    have hp : 0 ≤ (x + ε) ^ 2 / (4 * ε) := by positivity
    have hq : (x + ε) ^ 2 / (4 * ε) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ 3 * ε + x by linarith)]
    exact ⟨by linarith [max_le h₂ he.le], by linarith [le_max_right x 0]⟩
  · rw [not_le, lt_abs] at h
    rcases h with h | h
    · rwa [shoulder_right he.le h.le, max_eq_left (he.trans h).le, sub_self, abs_zero]
    · rw [shoulder_left he.le (by linarith), max_eq_right (by linarith), sub_self, abs_zero]
      exact he.le

theorem phase_left (he : 0 < ε) (hx : x ≤ -ε) : phase ε x = 0 := by
  simp [phase, max_eq_right (show x + ε ≤ 0 by linarith),
    max_eq_right (show x - ε ≤ 0 by linarith)]

theorem phase_right (he : 0 < ε) (hx : ε ≤ x) : phase ε x = 1 := by
  rw [phase, max_eq_left (by linarith), max_eq_left (by linarith)]
  field_simp
  ring

theorem phase_middle (_he : 0 < ε) (hx : |x| ≤ ε) : phase ε x = (x + ε) / (2 * ε) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  simp [phase, max_eq_left (show 0 ≤ x + ε by linarith),
    max_eq_right (show x - ε ≤ 0 by linarith)]

theorem phase_mem (he : 0 < ε) (x : ℝ) : phase ε x ∈ Icc (0 : ℝ) 1 := by
  by_cases h : |x| ≤ ε
  · rw [phase_middle he h]
    obtain ⟨ha,hb⟩ := abs_le.mp h
    refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [not_le, lt_abs] at h
    rcases h with h | h
    · rw [phase_right he h.le]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [phase_left he (by linarith)]
      exact ⟨le_rfl, zero_le_one⟩

theorem shoulder_derivative (he : 0 < ε) (x : ℝ) :
    HasDerivAt (shoulder ε) (phase ε x) x := by
  have h := (((posSq_derivative (x + ε)).comp x ((hasDerivAt_id' x).add_const ε)).fun_sub
    ((posSq_derivative (x - ε)).comp x ((hasDerivAt_id' x).sub_const ε))).div_const (4 * ε)
  rw [show shoulder ε = (fun x => (posSq (x + ε) - posSq (x - ε)) / (4 * ε)) from
    funext fun x => by simp [shoulder, he.ne']]
  have e : phase ε x =
      (2 * max (x + ε) 0 * 1 - 2 * max (x - ε) 0 * 1) / (4 * ε) := by
    unfold phase
    field_simp
    ring
  rw [e]
  exact h

theorem continuous_phase (ε : ℝ) : Continuous (phase ε) := by
  unfold phase
  fun_prop

theorem shoulder_smooth (he : 0 < ε) : ContDiff ℝ 1 (shoulder ε) := by
  rw [contDiff_one_iff_deriv]
  have h : deriv (shoulder ε) = phase ε := funext fun x => (shoulder_derivative he x).deriv
  rw [h]
  exact ⟨fun x => (shoulder_derivative he x).differentiableAt, continuous_phase _⟩

theorem shoulder_limit {α : Type*} {l : Filter α} {r z : α → ℝ}
    (hr : Tendsto r l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ r i) (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun i => shoulder (r i) (z i)) l (𝓝 (max x 0)) := by
  have hb : Tendsto (fun i => shoulder (r i) (z i) - max (z i) 0) l (𝓝 0) :=
    squeeze_zero_norm' (hn.mono fun i hi => by
      rw [Real.norm_eq_abs]
      exact shoulder_error hi _) hr
  simpa only [zero_add, sub_add_cancel] using hb.add (hz.max (tendsto_const_nhds (x := (0 : ℝ))))

end LeanK6.Divisibility.Regularization
