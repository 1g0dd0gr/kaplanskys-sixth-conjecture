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

public import LeanK6.Rigidity.AnnularTwists.CutRead
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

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
open scoped Classical unitInterval

open scoped ContDiff

namespace Spin

def angle (z : ℂ) : ℝ := 2 * Real.pi * Real.smoothTransition ((4 - ‖z‖^2) / 3)

theorem smooth_angle : ContDiff ℝ ∞ angle :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _))

theorem near {z : ℂ} (h : ‖z‖ ≤ 1) : angle z = 2 * Real.pi := by
  have e : 1 ≤ (4 - ‖z‖^2)/3 := by nlinarith [norm_nonneg z]
  rw [angle,Real.smoothTransition.one_of_one_le e,mul_one]

theorem outer {z : ℂ} (h : 2 ≤ ‖z‖) : angle z = 0 := by
  have e : (4 - ‖z‖^2)/3 ≤ 0 := by nlinarith
  rw [angle,Real.smoothTransition.zero_of_nonpos e,mul_zero]

def atTime (s : ℝ) (z : ℂ) := (Circle.exp (angle z * s) : ℂ) * z

theorem smooth (s : ℝ) : ContDiff ℝ ∞ (atTime s) := by
  change ContDiff ℝ ∞ (fun z => atTime s z)
  simp only [atTime,Circle.coe_exp]
  exact (ContDiff.cexp ((Complex.ofRealCLM.contDiff.comp
    (smooth_angle.mul contDiff_const)).mul contDiff_const)).mul contDiff_id

theorem inner (s : I) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    atTime s.val z = (Rotate.positiveCircle s : ℂ) * z := by rw [atTime,near hz];rfl

theorem beyond (s : ℝ) {z : ℂ} (hz : 2 ≤ ‖z‖) : atTime s z = z := by
  rw [atTime,outer hz,zero_mul,Circle.exp_zero,Circle.coe_one,one_mul]

theorem start (z : ℂ) : atTime 0 z = z := by
  rw [atTime,mul_zero,Circle.exp_zero,Circle.coe_one,one_mul]

theorem finish {z : ℂ} (h : z ∉ band) : atTime 1 z = z := by
  by_cases hz : 2 ≤ ‖z‖
  · exact beyond _ hz
  have k : ‖z‖ ≤ 1 := le_of_not_gt (fun g => h ⟨(lt_of_not_ge hz).le,g.le⟩)
  rw [atTime,near k,mul_one,Circle.exp_two_pi,Circle.coe_one,one_mul]

theorem length (s : ℝ) (z : ℂ) : ‖atTime s z‖ = ‖z‖ := by
  rw [atTime,norm_mul,Circle.norm_coe,one_mul]

theorem compose (s t : ℝ) (z : ℂ) : atTime s (atTime t z) = atTime (s+t) z := by
  have e : angle (atTime t z) = angle z := by rw [angle,length,angle]
  conv_rhs => rw [atTime]
  rw [atTime,e,mul_add,Circle.exp_add,Circle.coe_mul,mul_assoc]
  rfl

theorem cancel (s : ℝ) (z : ℂ) : atTime (-s) (atTime s z) = z := by
  rw [compose,neg_add_cancel,start]

end Spin

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
