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

public import LeanK6.Rigidity.Cohomology.Sphere.SphereSmooth

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval

namespace FramedMotion


open Topology Filter Rotate.Node
open scoped ContDiff

namespace Smooth

theorem inversion_regular : Global inversion := by
  intro z
  cases z using OnePoint.rec with
  | infty =>
    refine ⟨id,contDiffAt_id,Eventually.of_forall fun d => ?_⟩
    change inversion (inversion d) = coordinate (0 : ℂ) d
    rw [coordinate_finite,zero_add]
    exact inversion.symm_apply_apply _
  | coe z =>
    by_cases hz : z = 0
    · subst z
      refine ⟨id,contDiffAt_id,Eventually.of_forall fun d => ?_⟩
      rw [coordinate_finite,zero_add,show inversion (0 : ℂ) = OnePoint.infty from reciprocal_zero]
      rfl
    apply at_finite (u := fun w => w⁻¹) (contDiffAt_id.inv hz)
    filter_upwards [(continuousAt_id (x := z)).eventually_ne hz] with w hw
    exact reciprocal_of_ne hw

theorem inversion_diffeo : Diffeo inversion := ⟨inversion_regular,inversion_regular⟩

theorem affine_regular {f : Ambient} {a b : ℂ} (ha : a ≠ 0)
    (h : ∀ z : ℂ, f z = (↑(a*z+b) : TwoSphere)) (hi : f OnePoint.infty = OnePoint.infty) :
    Global f := by
  intro p
  cases p using OnePoint.rec with
  | coe z =>
    exact at_finite (u := fun w => a*w+b)
      ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const) (Eventually.of_forall h)
  | infty =>
    have hc : ContDiffAt ℝ ∞ (fun d : ℂ => a+b*d) 0 :=
      contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
    have hn : a+b*0 ≠ 0 := by simpa using ha
    refine ⟨fun d => d * (a+b*d)⁻¹,contDiffAt_id.mul (hc.inv hn),?_⟩
    filter_upwards [hc.continuousAt.eventually_ne hn] with d hd
    rw [hi]
    change f (reciprocal d) = reciprocal (d * (a+b*d)⁻¹)
    by_cases he : d = 0
    · rw [he,zero_mul,reciprocal_zero,hi]
    rw [reciprocal_of_ne he,h,reciprocal_of_ne (mul_ne_zero he (inv_ne_zero hd)),
      OnePoint.coe_eq_coe,mul_inv,inv_inv]
    field_simp

theorem relative_diffeo (p u : ℂ) (hu : u ≠ 0) :
    Diffeo (Punctured.relative p u hu).onePointCongr := by
  constructor
  · apply affine_regular (a := u⁻¹) (b := -p/u) (inv_ne_zero hu) _ rfl
    intro z
    change ((↑((z-p)/u) : TwoSphere)) = _
    rw [OnePoint.coe_eq_coe]
    field_simp
    ring
  apply affine_regular (a := u) (b := p) hu _ rfl
  intro z
  exact congrArg OnePoint.some (add_comm p (u*z))

theorem chart_diffeo {m : ℕ} (x : Ordered (m+1)) : Diffeo (Punctured.chart x) :=
  inversion_diffeo.comp (relative_diffeo _ _ _)

end Smooth


end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
