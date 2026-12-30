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

public import LeanK6.LinkInvariants.Annulus.Coincide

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
open Leg
variable {es : List (Event m)} {e f : Event m} {A B : Leg m}

def skew (a : ℝ) : E3 →L[ℝ] ℝ := EuclideanSpace.proj 0 + a • EuclideanSpace.proj 1

theorem skew_apply (a : ℝ) (v : E3) : skew a v = v 0 + a * v 1 := rfl

theorem skew_xy (a : ℝ) {x y : E3} (h : SameXY x y) : skew a x = skew a y := by
  rw [skew_apply,skew_apply,h.1,h.2]

def leanAt (s : ℝ) := Real.sin (2*π*s) / Real.cos (2*π*s)

theorem radial_velocity (hb : Smooth b) (ε : ℝ) (i : Fin m) (hs : s ∈ core) :
    skew (leanAt s) (deriv (wave b ε i) s) * Real.cos (2*π*s) = deriv (rad b ε i) s := by
  rw [skew_apply,leanAt,dx hb,dy hb]
  generalize hd : deriv (rad b ε i) s = d
  generalize hr : rad b ε i s = r
  rw [add_mul,mul_right_comm _ (_ + _),div_mul_cancel₀ _ (cosine_pos hs).ne']
  linear_combination d * Real.sin_sq_add_cos_sq (2*π*s)

theorem moment_slope {v : ℝ} (h : Crossing b e)
    (k : HasDerivAt (fun s => (unroll b i s).re) v e.time.val) :
    deriv (rad (quick b) ε i) (moment e) =
      rad (quick b) ε i (moment e) * (ε*(v*8)) := by
  have hu : HasDerivAt (fun s : ℝ => 8*s) 8 (moment e) := by
    simpa only [mul_one] using (hasDerivAt_id' (moment e)).const_mul 8
  have kt : HasDerivAt (fun s => (unroll b i s).re) v ((fun s => 8*s) (moment e)) := by
    simpa only [moment,mul_div_cancel₀ _ (show (8 : ℝ) ≠ 0 by norm_num)]
  have d : HasDerivAt (fun s => (unroll (quick b) i s).re) (v*8) (moment e) := by
    apply (kt.comp (moment e) hu).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (moment_inside h).1 (moment_inside h).2] with s hs
    rw [quick_mid b i (Ioo_subset_Icc_self hs)]
    rfl
  exact (d.const_mul ε).exp.deriv

theorem center_slopes (hb : Smooth b) (h : Crossing b e) (p : 0 < ε) :
    0 < skew (leanAt (moment e)) (deriv (arc b ε (rise e.left)) (moment e)) ∧
    skew (leanAt (moment e)) (deriv (arc b ε (rise e.right)) (moment e)) < 0 := by
  obtain ⟨v,hv,hl,hr⟩ := h.radial_slopes
  have hc := cosine_pos (moment_core e)
  constructor
  · rw [arc_rise,← mul_lt_mul_iff_left₀ hc, zero_mul,
      radial_velocity (smooth_quick hb) _ _ (moment_core e), moment_slope h hl]
    exact mul_pos (rad_pos ..) (by positivity)
  · rw [arc_rise,← mul_lt_mul_iff_left₀ hc, zero_mul,
      radial_velocity (smooth_quick hb) _ _ (moment_core e), moment_slope h hr]
    exact mul_neg_of_pos_of_neg (rad_pos ..) (mul_neg_of_pos_of_neg p (by linarith))

theorem higher (h : Crossing b e) (ε : ℝ) :
    (arc b ε (rise e.right) (moment e) 2 < arc b ε (rise e.left) (moment e) 2 ↔
      e.letter.over = true) ∧
    arc b ε (rise e.right) (moment e) 2 ≠ arc b ε (rise e.left) (moment e) 2 := by
  simp only [arc_rise,wave_z,quick_event]
  refine ⟨h.sign, fun he => h.different ((b e.time).property ?_)⟩
  exact Complex.ext (h.tie.1.trans h.tie.2.symm) he.symm

end LeanK6.Divisibility.Annulus
end

