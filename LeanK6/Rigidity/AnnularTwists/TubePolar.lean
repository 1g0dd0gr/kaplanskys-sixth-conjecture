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

public import LeanK6.Rigidity.AnnularTwists.TubeWidth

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

namespace Tube

def radius (δ s : ℝ) := 3/2 + s/δ

def polar (δ : ℝ) (q : ℝ × ℝ) : ℂ :=
  (radius δ q.2 : ℂ) * (Circle.exp q.1 : ℂ)

def coords (δ : ℝ) (z : ℂ) : ℝ × ℝ := (z.arg,δ * (‖z‖ - 3/2))

theorem radius_coords {δ : ℝ} (h : δ ≠ 0) (z : ℂ) :
    radius δ (coords δ z).2 = ‖z‖ := by
  simp only [radius,coords,mul_div_cancel_left₀ _ h]
  ring

theorem polar_coords {δ : ℝ} (h : δ ≠ 0) (z : ℂ) : polar δ (coords δ z) = z := by
  rw [polar,radius_coords h,Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem smooth_polar (δ : ℝ) : ContDiff ℝ ∞ (polar δ) := by
  have a : ContDiff ℝ ∞ (fun q : ℝ × ℝ => radius δ q.2) :=
    contDiff_const.add (contDiff_snd.div_const _)
  change ContDiff ℝ ∞ (fun q => polar δ q)
  simp only [polar,Circle.coe_exp]
  exact (Complex.ofRealCLM.contDiff.comp a).mul
    (ContDiff.cexp ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const))

theorem regular_polar {δ : ℝ} (h : δ ≠ 0) (q : ℝ × ℝ) (hr : 0 < radius δ q.2) :
    RegularAt (polar δ) q := by
  apply by_columns (smooth_polar δ) (v := (Circle.exp q.1 : ℂ) * Complex.I)
    (mul_ne_zero (Circle.coe_ne_zero _) Complex.I_ne_zero) hr.ne' (one_div_ne_zero h)
  · have a := (((hasDerivAt_id' q.1).ofReal_comp.mul_const Complex.I).cexp).const_mul
      (radius δ q.2 : ℂ)
    simpa only [polar,Complex.real_smul,Circle.coe_exp,Complex.ofReal_one,one_mul] using a
  have a := ((((hasDerivAt_id' q.2).div_const δ).const_add (3/2)).ofReal_comp).mul_const
    (Circle.exp q.1 : ℂ)
  have b : -Complex.I * ((Circle.exp q.1 : ℂ) * Complex.I) = (Circle.exp q.1 : ℂ) := by
    rw [neg_mul,mul_left_comm,Complex.I_mul_I,mul_neg_one,neg_neg]
  rw [b,Complex.real_smul]
  exact a

theorem coords_polar {δ : ℝ} (h : δ ≠ 0) {q : ℝ × ℝ} (hr : 0 < radius δ q.2) :
    coords δ (polar δ q) = ((Circle.exp q.1 : ℂ).arg,q.2) := by
  simp only [coords,polar,Complex.arg_ofReal_mul hr,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hr,Circle.norm_coe,mul_one]
  rw [radius,add_sub_cancel_left,mul_div_cancel₀ _ h]

def embed (γ : ℝ → ℂ) (δ : ℝ) (z : ℂ) : ℂ := normal γ (coords δ z)

theorem Curve.polar_eq {γ : ℝ → ℂ} (h : Curve γ) {δ : ℝ} (hd : δ ≠ 0)
    {q : ℝ × ℝ} (hr : 0 < radius δ q.2) :
    embed γ δ (polar δ q) = normal γ q := by
  rw [embed,coords_polar hd hr]
  exact h.normal_eq (Circle.exp_arg _) _

theorem Curve.regular_embed {γ : ℝ → ℂ} (h : Curve γ) {δ : ℝ} (hd : δ ≠ 0)
    {z : ℂ} (hz : 0 < ‖z‖) (a : RegularAt (normal γ) (coords δ z)) :
    RegularAt (embed γ δ) z := by
  have b : 0 < radius δ (coords δ z).2 := by rw [radius_coords hd]; exact hz
  have c : (embed γ δ ∘ polar δ) =ᶠ[𝓝 (coords δ z)] normal γ := by
    have d : Continuous fun q : ℝ × ℝ => radius δ q.2 :=
      continuous_const.add (continuous_snd.div_const _)
    filter_upwards [d.continuousAt.eventually (lt_mem_nhds b)] with q hq
    exact h.polar_eq hd hq
  simpa only [polar_coords hd] using a.through product_rank (regular_polar hd _ b) c

theorem Curve.core {γ : ℝ → ℂ} (h : Curve γ) {δ : ℝ} (hd : δ ≠ 0) (t : ℝ) :
    embed γ δ ((3/2 : ℂ) * (Circle.exp t : ℂ)) = γ t := by
  have a : 0 < radius δ 0 := by norm_num [radius]
  simpa only [normal_zero,polar,radius,zero_div,add_zero,Complex.ofReal_div,Complex.ofReal_ofNat]
    using h.polar_eq hd (q := (t,0)) a

end Tube

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
