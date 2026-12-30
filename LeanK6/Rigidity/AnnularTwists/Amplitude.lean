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

public import LeanK6.Rigidity.AnnularTwists.Bounds

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

open CompactDiffeo Fixed

variable {m : ℕ} {Q r u v : ℝ} {G : ℂ → ℂ}

def blend (s : I) (a b : ℝ) := (1-s.val)*a+s.val*b

@[simp] theorem blend_left (a b : ℝ) : blend 0 a b = a := by simp [blend]

@[simp] theorem blend_right (a b : ℝ) : blend 1 a b = b := by simp [blend]

@[simp] theorem blend_same (s : I) (a : ℝ) : blend s a a = a := by unfold blend; ring

theorem blend_mono (s : I) {a b c d : ℝ} (h : a ≤ b) (k : c ≤ d) :
    blend s a c ≤ blend s b d :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr s.2.2)) (mul_le_mul_of_nonneg_left k s.2.1)

theorem blend_pos (s : I) (hu : 0 < u) (hv : 0 < v) : 0 < blend s u v :=
  calc
    0 < min u v := lt_min hu hv
    _ = blend s (min u v) (min u v) := (blend_same s _).symm
    _ ≤ _ := blend_mono s (min_le_left _ _) (min_le_right _ _)

theorem blend_lt (s : I) (hu : u < r) (hv : v < r) : blend s u v < r := by
  have e := blend_mono s (le_max_left u v) (le_max_right u v)
  rw [blend_same] at e
  exact e.trans_lt (max_lt hu hv)

theorem blend_range (hq : 1 < Q) (hr : 0 < r) (s : I)
    (h : InRange Q r u) : InRange Q r (blend s u r) := by
  have e : r ≤ Q*r := le_mul_of_one_le_left hr.le hq.le
  constructor
  · exact (blend_mono s h.1 e).trans_eq (blend_same _ _)
  · rw [show Q * blend s u r = blend s (Q*u) (Q*r) by unfold blend; ring]
    exact (blend_same s r).symm.trans_le (blend_mono s h.2 e)

theorem range_lt {t : ℝ} (hq : 1 < Q)
    (hu : InRange Q r u) (hv : InRange Q t v) (hrt : Q^2 * r < t) : u < v := by
  have g : Q * (Q*r) < Q*v := by rw [← mul_assoc,← sq]; exact hrt.trans_le hv.2
  exact hu.1.trans_lt (lt_of_mul_lt_mul_left g (zero_le_one.trans hq.le))

def radial (G : ℂ → ℂ) (t : I) (r : ℝ) := shrink G t (r : ℂ)

def amplitude (G : ℂ → ℂ) (s t : I) (r : ℝ) : ℝ := blend s ‖radial G t r‖ r

structure Distortion (G : ℂ → ℂ) (Q : ℝ) : Prop where
  gt : 1 < Q
  bound : ∀ z : ℂ, ‖G z‖ ≤ Q * ‖z‖ ∧ ‖z‖ ≤ Q * ‖G z‖

namespace Distortion

theorem radial_range (h : Distortion G Q) (hr : 0 < r) (t : I) :
    InRange Q r ‖radial G t r‖ := by
  have e := shrink_bounds h.gt h.bound t (r : ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg hr.le] at e
  exact e

theorem radial_pos (h : Distortion G Q) (hr : 0 < r) (t : I) :
    0 < ‖radial G t r‖ :=
  pos_of_mul_pos_right (hr.trans_le (h.radial_range hr t).2) (zero_le_one.trans h.gt.le)

theorem amplitude_pos (h : Distortion G Q) (hr : 0 < r) (s t : I) :
    0 < amplitude G s t r := blend_pos s (h.radial_pos hr t) hr

theorem amplitude_range (h : Distortion G Q) (hr : 0 < r) (s t : I) :
    InRange Q r (amplitude G s t r) := blend_range h.gt hr s (h.radial_range hr t)

theorem amplitude_inj (h : Distortion G Q)
    {S : Finset (Fin m)} {a b : ℝ} {r : Fin m → ℝ} (hr : Scale S a b Q r) (s t : I) :
    Function.Injective (fun i => amplitude G s t (r i)) := by
  intro i j e
  by_contra hn
  have hx := h.amplitude_range (hr.pos i) s t
  have hy := h.amplitude_range (hr.pos j) s t
  rcases hr.gap i j hn with k|k
  · exact (range_lt h.gt hx hy k).ne e
  · exact (range_lt h.gt hy hx k).ne e.symm

end Distortion

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
