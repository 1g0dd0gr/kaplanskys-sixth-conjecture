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

public import LeanK6.Rigidity.Cohomology.Sphere.PencilRail
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # A continuously rooted positive meridian -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Petal
open LeanK6.ColoredSpheres.Braid DiskBraids Sheet PointCollisions
set_option maxHeartbeats 670000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4600
variable {m a b c : ℕ} {i j : Fin m} {f g : Perm m}

open scoped unitInterval
open Topology Filter Atlas Pencil
namespace Pulse

def arg (t : I) : ℝ := 2 * Real.pi * t.val

def unit (t : I) := Complex.exp ((arg t:ℂ) * Complex.I)

def branch (r : ℕ) (t : I) := Complex.exp ((↑(arg t / r : ℝ) : ℂ) * Complex.I)

theorem unit_cont : Continuous unit := by unfold unit arg;fun_prop
theorem branch_cont (r : ℕ) : Continuous (branch r) := by unfold branch arg;fun_prop

@[simp] theorem unit_start : unit 0 = 1 := by simp [unit,arg]
@[simp] theorem unit_finish : unit 1 = 1 := by simp [unit,arg,Complex.exp_two_pi_mul_I]
@[simp] theorem branch_start (r : ℕ) : branch r 0 = 1 := by simp [branch,arg]
@[simp] theorem branch_finish (r : ℕ) :
    branch r 1 = Complex.exp (2 * Real.pi * Complex.I / r) := by
  rw [branch,arg]
  congr 1
  simp;ring

@[simp] theorem unit_norm (t) : ‖unit t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] theorem branch_norm (r t) : ‖branch r t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem branch_power {r : ℕ} (hr : r ≠ 0) (t : I) : branch r t ^ r = unit t := by
  rw [branch,unit,← Complex.exp_nat_mul,Complex.ofReal_div,Complex.ofReal_natCast]
  congr 1
  field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast hr]

theorem quadrants (t : I) :
    ((Rail.square t).val.im = 1 ∧ 0 ≤ (unit t).im) ∨
    ((Rail.square t).val.re = -1 ∧ (unit t).re ≤ 0) ∨
    ((Rail.square t).val.im = -1 ∧ (unit t).im ≤ 0) ∨
    ((Rail.square t).val.re = 1 ∧ 0 ≤ (unit t).re) := by
  have h := t.property
  have pos := Real.pi_pos
  simp only [Rail.square,Path.trans_apply,unit,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,arg]
  split
  · split
    · left
      exact ⟨rfl,Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [h.1]) (by nlinarith)⟩
    · right;left
      exact ⟨rfl, Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)⟩
  · split
    · right;right;left
      refine ⟨rfl,?_⟩
      have u := Real.sin_nonneg_of_nonneg_of_le_pi
        (x:=2*Real.pi*t.val-Real.pi) (by nlinarith) (by nlinarith [h.2])
      rw [Real.sin_sub_pi] at u
      exact neg_nonneg.mp u
    · right;right;right
      refine ⟨rfl,?_⟩
      rw [← Real.cos_sub_two_pi]
      exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith [h.2])

def drift (u t : I) := (1-(u.val:ℂ))*(Rail.square t).val + u.val*unit t

theorem drift_cont : Continuous (Function.uncurry drift) := by
  exact (continuous_const.sub (Complex.continuous_ofReal.comp continuous_fst.subtype_val)
    |>.mul (Rail.square.continuous.comp continuous_snd).subtype_val).add
    ((Complex.continuous_ofReal.comp continuous_fst.subtype_val).mul (unit_cont.comp continuous_snd))

theorem drift_zero (t : I) : drift 0 t = (Rail.square t).val := by simp [drift]
theorem drift_one (t : I) : drift 1 t = unit t := by simp [drift]

theorem drift_ne (u t : I) : drift u t ≠ 0 := by
  rcases u.property.2.eq_or_lt with e|e
  · have h : u = 1 := Subtype.ext e
    rw [h,drift_one]
    exact Complex.exp_ne_zero _
  intro h
  have a := congrArg Complex.re h
  have b := congrArg Complex.im h
  simp [drift] at a b
  have g := u.property.1
  rcases quadrants t with ⟨w,k⟩|⟨w,k⟩|⟨w,k⟩|⟨w,k⟩
  · rw [w] at b; nlinarith
  · rw [w] at a; nlinarith
  · rw [w] at b; nlinarith
  · rw [w] at a; nlinarith

theorem end_drift (u : I) : drift u 1 = drift u 0 := by
  rw [drift,drift,Rail.square.source,Rail.square.target,unit_start,unit_finish]

end Pulse
end LeanK6.PeriodMaps.Sphere.Geo.Petal
