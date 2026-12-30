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

public import LeanK6.Rigidity.AnnularTwists.SmoothMarkMotion

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval ContDiff

open LeanK6.PeriodMaps.Atlas
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open Rotate Latitude
open Atlas.Punctures

namespace Spin

open PlaneFlow

def around (x : ℂ) (r t : ℝ) (z : ℂ) := x + (r:ℂ) * atTime t ((z-x)/(r:ℂ))

theorem joint : ContDiff ℝ ∞ (fun q : ℝ × ℂ => atTime q.1 q.2) := by
  have c : ContDiff ℝ ∞ (fun q : ℝ × ℂ => angle q.2 * q.1) :=
    (smooth_angle.comp contDiff_snd).mul contDiff_fst
  have d : ContDiff ℝ ∞ (fun q : ℝ × ℂ => ((angle q.2 * q.1 : ℝ):ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp c).mul contDiff_const
  simp only [atTime,Circle.coe_exp]
  exact d.cexp.mul contDiff_snd

variable (x : ℂ) {r : ℝ}

theorem scale_shift (r : ℝ) : ContDiff ℝ ∞ (fun q : ℝ × ℂ => (q.2-x)/(r:ℂ)) := by
  have c : ContDiff ℝ ∞ (fun q : ℝ × ℂ => q.2-x) := contDiff_snd.sub contDiff_const
  simp only [div_eq_mul_inv]
  exact c.mul contDiff_const

theorem scaled (r : ℝ) : ContDiff ℝ ∞ (fun q : ℝ × ℂ => atTime q.1 ((q.2-x)/(r:ℂ))) := by
  have c : ContDiff ℝ ∞ (fun q : ℝ × ℂ => (q.1,(q.2-x)/(r:ℂ))) :=
    contDiff_fst.prodMk (scale_shift x r)
  have e := joint.fun_comp c
  exact e

theorem smooth_around (r : ℝ) : ContDiff ℝ ∞ (fun q : ℝ × ℂ => around x r q.1 q.2) := by
  unfold around
  exact contDiff_const.add (contDiff_const.mul (scaled x r))

theorem away (hr : 0 < r) (t : ℝ) (z : ℂ) (hz : 2*r ≤ ‖z-x‖) :
    around x r t z = z := by
  have h : 2 ≤ ‖(z-x) / r‖ := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,le_div_iff₀ hr]
    exact hz
  rw [around,beyond _ h,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne'),add_sub_cancel]

theorem core (hr : 0 < r) (t : I) (z : ℂ) (hz : ‖z-x‖ ≤ r) :
    around x r t z = x + (positiveCircle t : ℂ) * (z-x) := by
  have h : ‖(z-x) / r‖ ≤ 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_le_one hr]
    exact hz
  rw [around,inner t h,mul_left_comm,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]

theorem zeroth (hr : 0 < r) : around x r 0 = id := by
  funext z
  rw [around,start,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne'),add_sub_cancel,id_eq]

theorem inverse (hr : 0 < r) (t : ℝ) (z : ℂ) :
    around x r (-t) (around x r t z) = z := by
  have hn := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [around,around,add_sub_cancel_left,mul_div_cancel_left₀ _ hn,cancel,
    mul_div_cancel₀ _ hn,add_sub_cancel]

theorem family_around (hr : 0 < r) : SmoothPlane (around x r) := by
  have d (t : ℝ) : ContDiff ℝ ∞ (around x r t) := by
    have c : ContDiff ℝ ∞ (fun z : ℂ => (t,z)) := contDiff_const.prodMk contDiff_id
    have e := (smooth_around x r).comp c
    exact e
  refine ⟨smooth_around x r,fun t => ⟨d t,fun z => ?_⟩,2*r+‖x‖,by positivity,?_⟩
  · exact inj_of_inverse ((d t).differentiable (by simp) z)
      ((d (-t)).differentiable (by simp) _) (Eventually.of_forall (inverse x hr t))
  intro t z hz
  exact away x hr t z ((le_sub_iff_add_le.mpr hz).trans (norm_sub_norm_le z x))

end Spin

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
