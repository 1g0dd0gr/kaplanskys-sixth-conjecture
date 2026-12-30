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

public import LeanK6.Rigidity.PeripheralLoops.Coordinate
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.BoundaryRigidity.Peripheral

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Orbifold
open scoped unitInterval Classical

open RootForms.Collar RealLift PowerSumCurve
variable {r : ℕ} [NeZero r]

def circle (s t : I) : ℂ := ((s:ℝ) / 2 : ℂ) * winding 1 t

def front (r : ℕ) (s t : I) : ℂ := root r ((s:ℝ)/2) * RootForms.Collar.lift r 1 t

def back (r : ℕ) (s t : I) : ℂ := (1-circle s t) ^ (1/(r:ℂ))

theorem continuous_circle : Continuous (fun p : I × I => circle p.1 p.2) := by
  unfold circle winding
  fun_prop

theorem norm_circle (s t : I) : ‖circle s t‖ = (s:ℝ)/2 := by
  have h : ‖winding 1 t‖ = 1 := by rw [← lift_power 1,norm_pow,norm_lift,one_pow]
  rw [circle,norm_mul,h,mul_one,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg s.property.1]
  norm_num

theorem slit (s t : I) : 0 < (1-circle s t).re := by
  rw [Complex.sub_re,Complex.one_re]
  linarith [Complex.re_le_norm (circle s t),norm_circle s t,s.property.2]

theorem continuous_front (r : ℕ) : Continuous (fun p : I × I => front r p.1 p.2) :=
  (root_continuous.comp (continuous_fst.subtypeVal.div_const 2)).mul
    ((lift_continuous _ _).comp continuous_snd)

theorem continuous_back (r : ℕ) : Continuous (fun p : I × I => back r p.1 p.2) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (continuousAt_const.sub continuous_circle.continuousAt).cpow continuousAt_const
      (Complex.mem_slitPlane_iff.mpr (.inl (slit _ _)))

theorem front_pow (s t : I) : front r s t ^ r = circle s t := by
  rw [front,mul_pow,lift_power,pow_root (div_nonneg s.property.1 (by norm_num : (0:ℝ) ≤ 2))]
  simp [circle]

theorem back_pow (s t : I) : back r s t ^ r = 1-circle s t := by
  rw [back,← Complex.cpow_mul_nat,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne r)),
    Complex.cpow_one]

theorem front_nonzero {s : I} (hs : s ≠ 0) (t : I) : front r s t ≠ 0 := by
  intro h
  have e := congrArg norm (front_pow (r:=r) s t)
  rw [h,zero_pow (NeZero.ne r),norm_zero,norm_circle] at e
  exact hs (Subtype.ext (by change (s:ℝ)=0; linarith))

theorem back_nonzero (s t : I) : back r s t ≠ 0 := by
  intro h
  have e := slit s t
  rw [← back_pow (r:=r),h,zero_pow (NeZero.ne r),Complex.zero_re] at e
  exact lt_irrefl _ e

theorem circle_start (s : I) : circle s 0 = ((s:ℝ) / 2:ℂ) := by simp [circle,winding]

theorem circle_end (s : I) : circle s 1 = circle s 0 := by
  simp [circle,winding,Complex.exp_two_pi_mul_I]

theorem front_end (s : I) : front r s 1 = (Moduli.generator r).val.val * front r s 0 := by
  rw [front,front,lift_end,lift_start,mul_one,mul_one,mul_comm]
  rfl

omit [NeZero r] in
theorem back_end (s : I) : back r s 1 = back r s 0 := by rw [back,back,circle_end]

theorem back_start (r : ℕ) (s : I) : back r s 0 = root r (1-(s:ℝ)/2) := by
  rw [back,circle_start,root,Complex.ofReal_cpow (by linarith [s.property.2] : 0 ≤ 1-(s:ℝ)/2)]
  push_cast
  rfl

end LeanK6.Divisibility.BoundaryRigidity.Peripheral
end
