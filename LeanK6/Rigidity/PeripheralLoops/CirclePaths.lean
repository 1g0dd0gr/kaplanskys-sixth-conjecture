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

public import LeanK6.Rigidity.PeripheralLoops.Rings
public import LeanK6.Rigidity.PeripheralLoops.Gaps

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

namespace Plane
open Paths

def number (b : Bool) (s : I) : ℂ := if b then 1-circle 1 s else circle 1 s

theorem avoids (b : Bool) (t : I) : number b t ≠ 0 ∧ number b t ≠ 1 := by
  have h : ‖circle 1 t‖ = (1:ℝ)/2 := norm_circle 1 t
  have a : circle 1 t ≠ 0 := fun e => by rw [e,norm_zero] at h;norm_num at h
  have d : circle 1 t ≠ 1 := fun e => by rw [e,norm_one] at h;norm_num at h
  cases b
  · exact ⟨a,d⟩
  exact ⟨sub_ne_zero.mpr d.symm,fun e => a (by
    have q : 1-circle 1 t = (1:ℂ) := e
    exact sub_eq_self.mp q)⟩

theorem begins (b : Bool) : number b 0 = center.val := by
  cases b <;> norm_num [number,circle_start,center]

theorem ends (b : Bool) : number b 1 = center.val := by
  cases b <;> norm_num [number,circle_end,circle_start,center]

theorem number_cont (b : Bool) : Continuous (number b) := by
  have c : Continuous (circle 1) := continuous_circle.comp (continuous_const.prodMk continuous_id)
  cases b
  · exact c
  exact continuous_const.sub c

def peripheral (b : Bool) : Path center center where
  toFun t := ⟨number b t,avoids b t⟩
  continuous_toFun := (number_cont b).subtype_mk _
  source' := Subtype.ext (begins b)
  target' := Subtype.ext (ends b)

theorem left_exp (s : I) : winding 1 (left s) =
    Complex.exp (↑((s:ℝ)*Real.pi) * Complex.I) := by
  unfold winding
  congr 1
  change (↑(1:ℤ):ℂ) * ↑((s:ℝ)/2) * _ = _
  push_cast
  ring

theorem right_exp (s : I) : winding 1 (right s) =
    -Complex.exp (↑((s:ℝ)*Real.pi) * Complex.I) := by
  rw [← Complex.exp_antiperiodic _]
  unfold winding
  congr 1
  change (↑(1:ℤ):ℂ) * ↑((1+(s:ℝ))/2) * _ = _
  push_cast
  ring

theorem turn (b : Bool) : peripheral b (left 1) = outside b := by
  apply Subtype.ext
  change number b (left 1) = _
  cases b <;> norm_num [number,outside,circle,left_exp,Complex.exp_pi_mul_I]

theorem left_im (s : I) : (circle 1 (left s)).im = Real.sin ((s:ℝ)*Real.pi)/2 := by
  rw [circle,left_exp]
  rw [Complex.mul_im,Complex.exp_ofReal_mul_I_im]
  simp
  ring

theorem right_im (s : I) : (circle 1 (right s)).im = -(Real.sin ((s:ℝ)*Real.pi)/2) := by
  rw [circle,right_exp]
  rw [Complex.mul_im,Complex.neg_im,Complex.exp_ofReal_mul_I_im]
  simp
  ring

theorem positive (s : I) (h : s ≠ 0) (u : s ≠ 1) : 0 < Real.sin ((s:ℝ)*Real.pi)/2 := by
  have a : 0 < (s:ℝ) := lt_of_le_of_ne s.property.1 (fun e => h (Subtype.ext e.symm))
  have c : (s:ℝ) < 1 := lt_of_le_of_ne s.property.2 (fun e => u (Subtype.ext e))
  exact half_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos a Real.pi_pos)
    (mul_lt_of_lt_one_left Real.pi_pos c))

theorem first_sheet (b : Bool) (s : I) : peripheral b (left s) ∈ sheet b := by
  by_cases h : s = 0
  · rw [h,left_zero,Path.source]; exact centered _
  by_cases u : s = 1
  · rw [u,turn]; exact .inl (away _)
  change inside b (number b (left s))
  right
  cases b <;> simp [number,sign,left_im,positive s h u]

theorem second_sheet (b : Bool) (s : I) : peripheral b (right s) ∈ sheet (!b) := by
  by_cases h : s = 0
  · rw [h,← together,turn]; exact .inl (away _)
  by_cases u : s = 1
  · rw [u,right_one,Path.target]; exact centered _
  change inside (!b) (number b (right s))
  right
  cases b <;> simp [number,sign,right_im,positive s h u]

end Plane

end LeanK6.Divisibility.BoundaryRigidity.Peripheral
end
