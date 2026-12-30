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

public import LeanK6.Rigidity.Cohomology.Sphere.SphereTracks
public import Mathlib.Analysis.InnerProductSpace.Basic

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
open scoped Classical unitInterval

namespace FramedMotion


namespace Local

def tent (r t : ℝ) : ℝ := max (r - |t-r|) 0

theorem tent_bound (r : ℝ) {t : ℝ} (ht : 0 ≤ t) : tent r t ≤ t := by
  unfold tent
  exact max_le (by linarith [neg_le_abs (t-r)]) ht

theorem tent_inner (r : ℝ) {t : ℝ} (ht : 0 ≤ t) (h : t ≤ r) :
    tent r t = t := by
  rw [tent,abs_of_nonpos (sub_nonpos.mpr h),show r - -(t-r) = t by ring,max_eq_left ht]

theorem tent_outer (r : ℝ) {t : ℝ} (h : 2*r ≤ t) : tent r t = 0 := by
  exact max_eq_right (by linarith [le_abs_self (t-r)])

theorem tent_sub (r t s : ℝ) : |tent r t - tent r s| ≤ |t-s| := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_cancel_right]

def retract (r : ℝ) (z : ℂ) := (tent r ‖z‖ / ‖z‖) • z

theorem retract_inner (r : ℝ) {z : ℂ} (h : ‖z‖ ≤ r) : retract r z = z := by
  by_cases hz : z = 0
  · rw [hz,retract,smul_zero]
  rw [retract,tent_inner _ (norm_nonneg _) h,div_self (norm_ne_zero_iff.mpr hz),one_smul]

theorem retract_outer (r : ℝ) {z : ℂ} (h : 2*r ≤ ‖z‖) : retract r z = 0 := by
  rw [retract,tent_outer _ h,zero_div,zero_smul]

theorem retract_coeff (r : ℝ) (z : ℂ) :
    0 ≤ tent r ‖z‖ / ‖z‖ ∧ tent r ‖z‖ / ‖z‖ ≤ 1 ∧
      tent r ‖z‖ / ‖z‖ * ‖z‖ = tent r ‖z‖ := by
  by_cases h : ‖z‖ = 0
  · have hh : tent r 0 = 0 := le_antisymm (tent_bound _ le_rfl) (le_max_right _ _)
    simp [h,hh]
  have hp := lt_of_le_of_ne (norm_nonneg z) (Ne.symm h)
  exact ⟨div_nonneg (le_max_right _ _) hp.le,(div_le_one hp).mpr
    (tent_bound _ hp.le),div_mul_cancel₀ _ h⟩

theorem retract_bound {r : ℝ} (h : 0 ≤ r) (z : ℂ) : ‖retract r z‖ ≤ r := by
  obtain ⟨ha,_,he⟩ := retract_coeff r z
  rw [retract,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,he]
  exact max_le (sub_le_self _ (abs_nonneg _)) h

theorem retract_sub (r : ℝ) (z w : ℂ) : ‖retract r z - retract r w‖ ≤ ‖z-w‖ := by
  let a := tent r ‖z‖ / ‖z‖
  let b := tent r ‖w‖ / ‖w‖
  obtain ⟨ha,ha',he⟩ := retract_coeff r z
  obtain ⟨hb,hb',he'⟩ := retract_coeff r w
  have hp : 0 ≤ ‖z-w‖^2 - (‖z‖-‖w‖)^2 := by
    refine sub_nonneg.mpr (sq_le_sq.mpr ?_)
    rw [abs_of_nonneg (norm_nonneg (z-w))]
    exact abs_norm_sub_norm_le _ _
  have hab : a*b ≤ 1 := (mul_le_mul_of_nonneg_right ha' hb).trans (by rw [one_mul]; exact hb')
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    _ = (a*‖z‖-b*‖w‖)^2 + a*b*(‖z-w‖^2 - (‖z‖-‖w‖)^2) := by
      change ‖a • z - b • w‖^2 = _
      rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
        norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,
        abs_of_nonneg hb]
      ring
    _ ≤ (‖z‖-‖w‖)^2 + 1*(‖z-w‖^2 - (‖z‖-‖w‖)^2) := by
      apply add_le_add _ (mul_le_mul_of_nonneg_right hab hp)
      rw [show a*‖z‖ = _ from he,show b*‖w‖ = _ from he']
      exact sq_le_sq.mpr (tent_sub _ _ _)
    _ = _ := by ring

theorem retract_continuous (r : ℝ) : Continuous (retract r) := by
  refine (show LipschitzWith 1 (retract r) from LipschitzWith.of_dist_le_mul ?_).continuous
  intro z w
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
  exact retract_sub _ _ _

end Local


end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
