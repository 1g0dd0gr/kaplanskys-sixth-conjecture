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

public import LeanK6.LinkInvariants.Annulus.Speed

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

def squash (ε : ℝ) (z : ℂ) : ℂ := ⟨ε*z.re,z.im⟩

theorem squash_inj (h : 0 < ε) : Injective (squash ε) := by
  intro x y e
  exact Complex.ext (mul_left_cancel₀ h.ne' (congrArg Complex.re e)) (show (squash ε x).im = (squash ε y).im from congrArg Complex.im e)

def wave (b : Travel g) (ε : ℝ) (i : Fin m) (s : ℝ) :=
  tube ((s : Turn), squash ε (unroll b i s))

theorem wave_add (b : Travel g) (ε : ℝ) (i : Fin m) (s : ℝ) (k : ℤ) :
    wave b ε i (s+k) = wave b ε ((g ^ k) i) s := by
  rw [wave,turn_eq_iff.mpr (show ∃ n : ℤ, s+k = s+n from ⟨k,rfl⟩),unroll_add,wave]

theorem wave_inj (h : 0 < ε) :
    wave b ε i s = wave b ε j t ↔ revolve b i s = revolve b j t := by
  simp only [wave, revolve, tube_injective.eq_iff, Prod.mk.injEq, (squash_inj h).eq_iff]

def orbit (b : Travel g) (ε : ℝ) (c : Component g) (t : ℝ) :=
  wave b ε c.out (turns c * t)

theorem orbit_one (b : Travel g) : orbit b 1 = circuit b := by
  have e : ∀ z, squash 1 z = z := fun z => Complex.ext (one_mul _) rfl
  funext c t
  rw [orbit,wave,e]
  rfl

theorem periodic_orbit (b : Travel g) (ε : ℝ) (c : Component g) :
    Periodic (orbit b ε c) 1 := by
  intro t
  have e := (turns_fix_iff c (turns c)).mpr dvd_rfl
  have r := wave_add b ε c.out (turns c * t) (turns c)
  rw [e, Int.cast_natCast] at r
  rw [orbit, mul_add, mul_one, r, orbit]

theorem embedded_orbit (b : Travel g) (h : 0 < ε) : Embedded (orbit b ε) :=
  fun c d s t e => circuits_embedded b c d s t ((wave_inj h).mp e)

def rad (b : Travel g) (ε : ℝ) (i : Fin m) (s : ℝ) :=
  Real.exp (ε*(unroll b i s).re)

theorem rad_pos (b : Travel g) (ε : ℝ) (i : Fin m) (s : ℝ) :
    0 < rad b ε i s := Real.exp_pos _

theorem wave_x (b : Travel g) (ε : ℝ) (i : Fin m) (s : ℝ) :
    wave b ε i s 0 = rad b ε i s * Real.cos (2*π*s) := by
  change (polar _).re = _
  simp only [polar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, rad, squash]

theorem wave_y (b : Travel g) (ε : ℝ) (i : Fin m) (s : ℝ) :
    wave b ε i s 1 = rad b ε i s * Real.sin (2*π*s) := by
  change (polar _).im = _
  simp only [polar, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, rad, squash]

theorem wave_z (b : Travel g) (ε : ℝ) (i : Fin m) (s : ℝ) :
    wave b ε i s 2 = (unroll b i s).im := rfl

attribute [local fun_prop] smooth_re smooth_im

theorem smooth_wave (hb : Smooth b) (ε : ℝ) (i : Fin m) :
    ContDiff ℝ ∞ (wave b ε i) := by
  have hu := smooth_unroll hb i
  apply contDiff_euclidean.mpr
  intro j
  change ContDiff ℝ ∞ (fun s => wave b ε i s j)
  fin_cases j
  · change ContDiff ℝ ∞ (fun s => wave b ε i s 0)
    simp_rw [wave_x,rad]
    fun_prop
  · change ContDiff ℝ ∞ (fun s => wave b ε i s 1)
    simp_rw [wave_y,rad]
    fun_prop
  · change ContDiff ℝ ∞ (fun s => wave b ε i s 2)
    simp_rw [wave_z]
    fun_prop

theorem smooth_orbit (hb : Smooth b) (ε : ℝ) (c : Component g) :
    ContDiff ℝ ∞ (orbit b ε c) :=
  (smooth_wave hb ε c.out).comp (contDiff_const.mul contDiff_id)

end LeanK6.Divisibility.Annulus
end

