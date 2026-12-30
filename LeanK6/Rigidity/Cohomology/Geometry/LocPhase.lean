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

public import Mathlib.Analysis.Complex.Circle
public import LeanK6.Rigidity.Cohomology.Geometry.RingPath

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Unit phase normalized to one at the base point of the punctured plane. Rotation
represents a generator of its fundamental group.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ}
namespace Latitude
open Atlas Punctures


def phase (z : Needle) : Circle :=
  ⟨(‖z.val‖:ℂ)⁻¹ * (-Complex.I * z.val),by
    have hz : ‖z.val‖ ≠ 0 := norm_ne_zero_iff.mpr z.property
    apply mem_sphere_zero_iff_norm.mpr
    simp [hz]⟩

theorem phase_cont : Continuous phase := by
  apply Continuous.subtype_mk
  exact ((Complex.continuous_ofReal.comp continuous_subtype_val.norm).inv₀
    (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.property))).mul
      (continuous_const.mul continuous_subtype_val)

theorem phase_re (z : Needle) :
    (phase z : ℂ).re = ‖z.val‖⁻¹ * z.val.im := by
  change ((‖z.val‖:ℂ)⁻¹ * (-Complex.I * z.val)).re = _
  rw [← Complex.ofReal_inv]
  simp

theorem phase_im (z : Needle) :
    (phase z : ℂ).im = ‖z.val‖⁻¹ * (-z.val.re) := by
  change ((‖z.val‖:ℂ)⁻¹ * (-Complex.I * z.val)).im = _
  rw [← Complex.ofReal_inv]
  simp

@[simp] theorem phase_upper : phase one.upper = 1 := by
  apply Circle.coe_injective
  change (‖Complex.I‖:ℂ)⁻¹ * (-Complex.I * Complex.I) = 1
  simp

@[simp] theorem phase_lower : (phase one.lower : ℂ) = -1 := by
  change (‖-Complex.I‖:ℂ)⁻¹ * (-Complex.I * -Complex.I) = -1
  simp

theorem phase_hi {z : Needle} (h : 0 < z.val.im) : 0 < (phase z : ℂ).re := by
  rw [phase_re]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr z.property)) h

theorem phase_lo {z : Needle} (h : z.val.im < 0) : (phase z : ℂ).re < 0 := by
  rw [phase_re]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr z.property)) h

theorem phase_left {z : Needle} (h : z.val.re < 0) : 0 < (phase z : ℂ).im := by
  rw [phase_im]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr z.property)) (neg_pos.mpr h)

theorem phase_right {z : Needle} (h : 0 < z.val.re) : (phase z : ℂ).im < 0 := by
  rw [phase_im]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr z.property)) (neg_lt_zero.mpr h)

end Latitude
end LeanK6.PeriodMaps.Sphere.Geo
