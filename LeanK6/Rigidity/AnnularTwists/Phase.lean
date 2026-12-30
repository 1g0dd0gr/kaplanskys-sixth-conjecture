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

public import LeanK6.Rigidity.AnnularTwists.Amplitude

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

open CompactDiffeo

variable {U : Set TwoSphere} {a b Q r : ℝ} {G : ℂ → ℂ} {m : ℕ}

theorem direction_one {z : ℂ} {p : z ≠ 0} (hr : 0 < r) (e : z = (r : ℂ)) :
    SNC.direction z p = 1 := by
  apply Circle.coe_injective
  change (‖z‖ : ℂ)⁻¹ * z = 1
  rw [e,Complex.norm_real,Real.norm_of_nonneg hr.le,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')]

namespace Distortion

variable (D : Distortion G Q)

def phase (hr : 0 < r) (t : I) : Circle :=
  SNC.direction (radial G t r) (norm_pos_iff.mp (D.radial_pos hr t))

theorem phase_mul (hr : 0 < r) (t : I) :
    (‖radial G t r‖ : ℂ) * (D.phase hr t : ℂ) = radial G t r :=
  mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (D.radial_pos hr t).ne') _

theorem continuous_phase {X : Type*} [TopologicalSpace X] (h : CompactDiffeo G)
    {u : X → ℝ} (hu : ∀ x, 0 < u x) (cu : Continuous u)
    {t : X → I} (ct : Continuous t) :
    Continuous (fun x => D.phase (hu x) (t x)) :=
  SNC.direction_continuous _ (h.shrink_continuous.comp
    (ct.prodMk (Complex.continuous_ofReal.comp cu))) (fun x => norm_pos_iff.mp (D.radial_pos (hu x) _))

theorem phase_zero (hr : 0 < r) : D.phase hr 0 = 1 := by
  apply direction_one hr
  rw [radial,shrink_start,id_eq]

theorem phase_finish (hr : 0 < r) (e : G (r : ℂ) = (r : ℂ)) : D.phase hr 1 = 1 := by
  apply direction_one hr
  rw [radial,shrink_finish,e]

theorem phase_far (f : Fixed U G) (h : Zone U a b) (hr : 0 < r) (g : b ≤ r) (t : I) :
    D.phase hr t = 1 := by
  apply direction_one hr
  exact f.outside h _ _ (by rwa [Complex.norm_real,Real.norm_of_nonneg hr.le])

def common (f : Fixed U G) (h : Zone U a b) : Path (1 : Circle) 1 where
  toFun t := D.phase (half_pos h.positive) t
  continuous_toFun := D.continuous_phase f.regular (fun _ => half_pos h.positive)
    continuous_const continuous_id
  source' := D.phase_zero _
  target' := D.phase_finish _ (f.small h _ (by
    rw [Complex.norm_real,Real.norm_of_nonneg (half_pos h.positive).le]
    exact half_lt_self h.positive))

end Distortion

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
