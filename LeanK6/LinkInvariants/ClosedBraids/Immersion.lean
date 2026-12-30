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
public import LeanK6.LinkInvariants.ClosedBraids.Smooth
public import LeanK6.LinkInvariants.Framing.Control
public import LeanK6.LinkInvariants.Framing.Classification
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.SpatialBraid

open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo

variable {m : ℕ}

open LeanK6.Divisibility.LinkApprox Function
open LeanK6.Divisibility.Framing (Nonvertical nonvertical_iff blackboard RegularDirection
  periodic_derivative correction twistedBoard_zero)
open scoped ContDiff Real
attribute [local fun_prop] smooth_re smooth_im

variable {g : Perm m} {b : Travel g}

def speed (c : Component g) : ℝ := 2 * π * turns c

theorem speed_pos (c : Component g) : 0 < speed c := by
  have ht := turns_pos c
  unfold speed
  positivity

def radius (b : Travel g) (c : Component g) (t : ℝ) : ℝ :=
  Real.exp (unroll b c.out (turns c * t)).re

theorem smooth_radius (hb : Smooth b) (c : Component g) : ContDiff ℝ ∞ (radius b c) := by
  have hu := smooth_unroll hb c.out
  unfold radius
  fun_prop

theorem circuit_x (b : Travel g) (c : Component g) (t : ℝ) :
    circuit b c t 0 = radius b c t * Real.cos (speed c * t) := by
  change (polar _).re = _
  simp only [polar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, AddCircle.toCircle_apply_mk, div_one,
    Circle.coe_exp, Complex.exp_ofReal_mul_I_re, radius, speed, mul_assoc]

theorem circuit_y (b : Travel g) (c : Component g) (t : ℝ) :
    circuit b c t 1 = radius b c t * Real.sin (speed c * t) := by
  change (polar _).im = _
  simp only [polar, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, AddCircle.toCircle_apply_mk, div_one,
    Circle.coe_exp, Complex.exp_ofReal_mul_I_im, radius, speed, mul_assoc]

theorem circuit_z (b : Travel g) (c : Component g) (t : ℝ) :
    circuit b c t 2 = (unroll b c.out (turns c * t)).im := rfl

theorem smooth_circuit (hb : Smooth b) (c : Component g) : ContDiff ℝ ∞ (circuit b c) := by
  have hr := smooth_radius hb c
  have hu := smooth_unroll hb c.out
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun t => circuit b c t 0)
    simp_rw [circuit_x]
    fun_prop
  · change ContDiff ℝ ∞ (fun t => circuit b c t 1)
    simp_rw [circuit_y]
    fun_prop
  · change ContDiff ℝ ∞ (fun t => circuit b c t 2)
    simp_rw [circuit_z]
    fun_prop

theorem angular_velocity (hb : Smooth b) (c : Component g) (t : ℝ) :
    circuit b c t 0 * deriv (circuit b c) t 1 -
      circuit b c t 1 * deriv (circuit b c) t 0 = (radius b c t)^2 * speed c := by
  have h := ((contDiff_infty_iff_deriv.mp (smooth_circuit hb c)).1 t).hasDerivAt
  have hxy (i : Fin 3) : HasDerivAt (fun s => circuit b c s i) (deriv (circuit b c) t i) t :=
    ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h)
  have hx := hxy 0
  have hy := hxy 1
  simp_rw [circuit_x] at hx
  simp_rw [circuit_y] at hy
  have hd : HasDerivAt (fun t => speed c * t) (speed c) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (speed c)
  have hr := ((contDiff_infty_iff_deriv.mp (smooth_radius hb c)).1 t).hasDerivAt
  rw [circuit_x, circuit_y, hx.unique (hr.fun_mul hd.cos), hy.unique (hr.fun_mul hd.sin)]
  linear_combination ((radius b c t)^2 * speed c) * Real.sin_sq_add_cos_sq (speed c * t)

theorem angular_velocity_pos (hb : Smooth b) (c : Component g) (t : ℝ) :
    0 < circuit b c t 0 * deriv (circuit b c) t 1 -
      circuit b c t 1 * deriv (circuit b c) t 0 := by
  rw [angular_velocity hb]
  exact mul_pos (pow_pos (Real.exp_pos _) _) (speed_pos _)

theorem regular_circuit (hb : Smooth b) (c : Component g) :
    RegularDirection (deriv (circuit b c)) := by
  refine ⟨(contDiff_infty_iff_deriv.mp (smooth_circuit hb c)).2.continuous,
    periodic_derivative (periodic_circuit b c), ?_⟩
  intro t
  rw [nonvertical_iff]
  by_contra! hn
  have hp := angular_velocity_pos hb c t
  simp [hn.1, hn.2] at hp

def euclidean (hb : Smooth b) : C1Link (Component g) E3 where
  curve := circuit b
  periodic := periodic_circuit b
  smooth c := (smooth_circuit hb c).of_le (by simp)
  immersed c t := ((regular_circuit hb c).nonvertical t).ne_zero
  embedded := circuits_embedded b

theorem smooth_blackboard : ContDiff ℝ ∞ blackboard := by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.neg
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  · exact contDiff_const

def board (hb : Smooth b) : Framing (euclidean hb) where
  vector c := blackboard ∘ deriv (circuit b c)
  periodic c := (periodic_derivative (periodic_circuit b c)).comp _
  smooth c := (smooth_blackboard.comp
    (contDiff_infty_iff_deriv.mp (smooth_circuit hb c)).2).of_le (by simp)
  transverse c := by
    have h := ((regular_circuit hb c).transverse_twistedBoard 0).transverse
    rw [twistedBoard_zero] at h
    exact h

theorem correction_zero (hb : Smooth b) (c : Component g) :
    correction (deriv (circuit b c)) ((board hb).vector c) = 0 := by
  have h := (regular_circuit hb c).correction_twistedBoard 0
  rw [twistedBoard_zero] at h
  exact h

end LeanK6.Divisibility.SpatialBraid
end

