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

public import LeanK6.LinkInvariants.Annulus.Wave

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Annulus
open SpatialBraid LinkLimit LinkApprox Framing LeanK6.Statements.Links
open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo
open Set Filter Topology Function
open scoped Classical ContDiff Real
variable {m n : ℕ} {g : Equiv.Perm (Fin m)} {b : Travel g} {i j : Fin m}
    {s t u r a d ε : ℝ} {I J C : Type*} {l : Filter I} {D : Type}

attribute [local fun_prop] smooth_re smooth_im

theorem smooth_rad (hb : Smooth b) (ε : ℝ) (i : Fin m) :
    ContDiff ℝ ∞ (rad b ε i) := by
  have h := smooth_unroll hb i
  unfold rad
  fun_prop

theorem coordinate {f : ℝ → E3} (h : Differentiable ℝ f) (s : ℝ) (j : Fin 3) :
    HasDerivAt (fun t => f t j) (deriv f s j) s :=
  (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (h s).hasDerivAt

theorem angle_deriv (s : ℝ) : HasDerivAt (fun t => 2*π*t) (2*π) s := by
  simpa only [mul_one] using (hasDerivAt_id' s).const_mul (2*π)

theorem dx (hb : Smooth b) (ε : ℝ) (i : Fin m) (s : ℝ) :
    deriv (wave b ε i) s 0 =
      deriv (rad b ε i) s * Real.cos (2*π*s) +
        rad b ε i s * (-Real.sin (2*π*s) * (2*π)) := by
  have h := coordinate ((smooth_wave hb ε i).differentiable (by simp)) s 0
  simp_rw [wave_x] at h
  exact h.unique ((((smooth_rad hb ε i).differentiable (by simp)) s).hasDerivAt.fun_mul (angle_deriv s).cos)

theorem dy (hb : Smooth b) (ε : ℝ) (i : Fin m) (s : ℝ) :
    deriv (wave b ε i) s 1 =
      deriv (rad b ε i) s * Real.sin (2*π*s) +
        rad b ε i s * (Real.cos (2*π*s) * (2*π)) := by
  have h := coordinate ((smooth_wave hb ε i).differentiable (by simp)) s 1
  simp_rw [wave_y] at h
  exact h.unique ((((smooth_rad hb ε i).differentiable (by simp)) s).hasDerivAt.fun_mul (angle_deriv s).sin)

theorem velocity (hb : Smooth b) (ε : ℝ) (i : Fin m) (s : ℝ) :
    wave b ε i s 0 * deriv (wave b ε i) s 1 -
      wave b ε i s 1 * deriv (wave b ε i) s 0 = (rad b ε i s)^2 * (2*π) := by
  rw [wave_x,wave_y,dx hb,dy hb]
  linear_combination (rad b ε i s)^2 * (2*π) * Real.sin_sq_add_cos_sq (2*π*s)

theorem nonvertical_wave (hb : Smooth b) (ε : ℝ) (i : Fin m) (s : ℝ) :
    Nonvertical (deriv (wave b ε i) s) := by
  rw [nonvertical_iff]
  by_contra! h
  have w := velocity hb ε i s
  have hr := rad_pos b ε i s
  rw [h.1,h.2,mul_zero,mul_zero,sub_zero] at w
  exact (show 0 < (rad b ε i s)^2 * (2*π) by positivity).ne w

theorem deriv_orbit (hb : Smooth b) (ε : ℝ) (c : Component g) (s : ℝ) :
    deriv (orbit b ε c) s =
      (turns c : ℝ) • deriv (wave b ε c.out) (turns c*s) := by
  have e : HasDerivAt (fun t : ℝ => (turns c : ℝ)*t) (turns c) s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul (turns c : ℝ)
  exact (((smooth_wave hb ε c.out).differentiable (by simp) _).hasDerivAt.scomp s e).deriv

theorem nonvertical_orbit (hb : Smooth b) (ε : ℝ) (c : Component g) (s : ℝ) :
    Nonvertical (deriv (orbit b ε c) s) := by
  have ht : (turns c : ℝ) ≠ 0 := by exact_mod_cast (turns_pos c).ne'
  rw [deriv_orbit hb]
  simpa only [nonvertical_iff,PiLp.smul_apply,smul_eq_mul,mul_ne_zero_iff,ht,ne_eq,
    not_false_eq_true,true_and] using nonvertical_wave hb ε c.out (turns c*s)

end LeanK6.Divisibility.Annulus
end

