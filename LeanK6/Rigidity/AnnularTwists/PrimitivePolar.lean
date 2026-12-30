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

public import LeanK6.Rigidity.AnnularTwists.LocalIndex
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

namespace Primitive

def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem clip_cont : Continuous clip :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clip_mem (x : ℝ) : clip x ∈ Icc (-1) 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_of {x : ℝ} (h : x ∈ Icc (-1) 1) : clip x = x :=
  (congrArg (max (-1)) (min_eq_right h.2)).trans (max_eq_right h.1)

theorem clip_zero : clip 0 = 0 := clip_of ⟨by norm_num,by norm_num⟩

theorem clip_eq_zero {x : ℝ} (h : clip x = 0) : x = 0 := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · exact ((max_lt (by norm_num : (-1:ℝ) < 0) ((min_le_right 1 x).trans_lt hx)).ne h).elim
  · exact hx
  exact ((lt_max_of_lt_right (lt_min zero_lt_one hx) : 0 < clip x).ne' h).elim

def radius (x : ℝ) : ℝ := (3 + clip x) / 2

theorem radius_mem (x : ℝ) : radius x ∈ Icc 1 2 := by
  obtain ⟨l,r⟩ := clip_mem x
  unfold radius
  constructor <;> linarith

def turn (y : ℝ) := Circle.exp (-Real.pi * clip y)

def point (x y : ℝ) : ℂ := (turn y : ℂ) * (radius x : ℂ)

theorem continuous_point {X : Type*} [TopologicalSpace X] {x y : X → ℝ}
    (hx : Continuous x) (hy : Continuous y) : Continuous (fun z => point (x z) (y z)) :=
  (Circle.exp.continuous.comp (continuous_const.mul (clip_cont.comp hy))).subtypeVal.mul
    (Complex.continuous_ofReal.comp ((continuous_const.add (clip_cont.comp hx)).div_const _))

theorem point_norm (x y : ℝ) : ‖point x y‖ = radius x := by
  rw [point,norm_mul,Circle.norm_coe,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans (radius_mem _).1)]

theorem point_mem (x y : ℝ) : point x y ∈ middle := by
  apply Collar.band_middle
  rw [band,mem_ofPred_eq,point_norm]
  exact ⟨(radius_mem _).2,(radius_mem _).1⟩

theorem point_zero (x : ℝ) : point x 0 = (radius x : ℂ) := by
  rw [point,turn,clip_zero,mul_zero,Circle.exp_zero,Circle.coe_one,one_mul]

theorem point_base : point 0 0 = 3/2 := by
  rw [point_zero,radius,clip_zero,add_zero]
  norm_num

theorem turn_edge : turn 1 = turn (-1) := by
  rw [turn,turn,clip_of ⟨by norm_num,le_rfl⟩,clip_of ⟨le_rfl,by norm_num⟩,
    show -Real.pi * 1 = -Real.pi * (-1) - 2 * Real.pi by ring,Circle.exp_sub_two_pi]

theorem turn_inj {y : ℝ} (h : turn y = 1) : y = 0 := by
  let t := -Real.pi * clip y
  have b : |t| ≤ Real.pi := by
    rw [show t = _ * _ from rfl,abs_mul,abs_neg,abs_of_pos Real.pi_pos]
    exact mul_le_of_le_one_right Real.pi_pos.le (abs_le.mpr (clip_mem y))
  have w : max t 0 - min t 0 < 2 * Real.pi := by
    rw [max_sub_min_eq_abs,zero_sub,abs_neg]
    linarith [Real.pi_pos]
  have e : t = 0 := Circle.exp_injOn_Icc w ⟨min_le_left _ _,le_max_left _ _⟩
    ⟨min_le_right _ _,le_max_right _ _⟩ (h.trans Circle.exp_zero.symm)
  exact clip_eq_zero ((mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr Real.pi_pos.ne'))

theorem point_inj {x y u : ℝ} (h : point x y = point u 0) :
    clip x = clip u ∧ y = 0 := by
  have e : radius x = radius u := by rw [← point_norm x y,h,point_norm]
  refine ⟨by unfold radius at e; linarith,turn_inj ?_⟩
  rw [point_zero,point,e] at h
  apply Circle.coe_injective
  rw [Circle.coe_one]
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr
    (zero_lt_one.trans_le (radius_mem u).1).ne') (h.trans (one_mul _).symm)

end Primitive

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
