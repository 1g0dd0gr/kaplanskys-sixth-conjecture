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

public import LeanK6.Rigidity.TangentDirections.Families

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

namespace Tangent

open Local

def bound : ℝ := gripCost 1 + 1

theorem bound_pos : 0 < bound := by unfold bound; positivity

def allowance : ℝ := 1 / (2 * bound)

theorem allowance_pos : 0 < allowance := div_pos one_pos (mul_pos two_pos bound_pos)

theorem allowance_mul : allowance * bound < 1 := by
  rw [allowance,div_mul_eq_mul_div,one_mul]
  rw [div_lt_one (mul_pos two_pos bound_pos)]
  linarith [bound_pos]

def cap (r : ℝ) (z : ℂ) := r • grip 1 (r⁻¹ • z)

theorem cap_smooth (r : ℝ) : ContDiff ℝ ∞ (cap r) :=
  ((grip_smooth 1).comp (contDiff_id.const_smul r⁻¹)).const_smul r

variable {r : ℝ} (hr : 0 < r)
include hr

theorem cap_inner {z : ℂ} (hz : ‖z‖ ≤ r) : cap r z = z := by
  have h : ‖r⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le]
    exact (inv_mul_le_iff₀ hr).mpr (by rwa [mul_one])
  rw [cap,grip,amplitude_inner one_pos h,Complex.ofReal_one,one_mul,smul_inv_smul₀ hr.ne']

theorem cap_outer {z : ℂ} (hz : 2*r ≤ ‖z‖) : cap r z = 0 := by
  have h : 2*1 ≤ ‖r⁻¹ • z‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le]
    exact (le_inv_mul_iff₀ hr).mpr (by rwa [mul_one,mul_comm])
  rw [cap,grip,amplitude_outer one_pos h,zero_mul,smul_zero]

theorem cap_bound (z : ℂ) : ‖cap r z‖ ≤ 2*r := by
  by_cases h : 2*r ≤ ‖z‖
  · rw [cap_outer hr h,norm_zero]
    positivity
  have hw (w : ℂ) : ‖amplitude 1 w‖ ≤ 1 := by
    rw [amplitude,Complex.ofReal_one,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (bump 1).nonneg]
    exact (bump 1).le_one
  refine le_trans ?_ (le_of_not_ge h)
  rw [cap,grip,norm_smul,norm_mul,norm_smul,Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg (inv_pos.mpr hr).le]
  calc
    _ ≤ r * (1 * (r⁻¹ * ‖z‖)) := by gcongr; exact hw _
    _ = ‖z‖ := by rw [one_mul,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

theorem cap_sub (z w : ℂ) : ‖cap r z - cap r w‖ ≤ bound * ‖z-w‖ := by
  rw [cap,cap,← smul_sub,norm_smul,Real.norm_of_nonneg hr.le]
  refine (mul_le_mul_of_nonneg_left ((grip_bound 1).choose_spec.norm_sub_le _ _) hr.le).trans ?_
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le]
  change r * ((gripCost 1 : ℝ) * (r⁻¹ * ‖z-w‖)) ≤ _
  rw [mul_left_comm,← mul_assoc r,mul_inv_cancel₀ hr.ne',one_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

end Tangent

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
