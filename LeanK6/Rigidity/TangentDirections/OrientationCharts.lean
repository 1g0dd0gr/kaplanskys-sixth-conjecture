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

public import LeanK6.Rigidity.TangentDirections.Orientation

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
open ColoredDisk ColoredDisk.FramedLifts Endpoint Set
open scoped OnePoint Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

namespace Smooth

open Tangent Differential

open Rotate.Node

def Recenter (p : TwoSphere) (x : ℂ) (a : ℂ → ℂ) :=
  ∀ᶠ z : ℂ in 𝓝 0, coordinate p (x+z : ℂ) = coordinate (coordinate p x) (a z)

theorem recenter (p : TwoSphere) (x : ℂ) :
    ∃ (a : ℂ → ℂ) (L : Matrix), a 0 = 0 ∧ HasFDerivAt a L 0 ∧
      0 < jacobian L ∧ Recenter p x a := by
  by_cases hx : x = 0
  · subst x
    refine ⟨id,_,rfl,hasFDerivAt_id _,by rw [jacobian_id]; exact one_pos,?_⟩
    exact Eventually.of_forall fun z => by rw [zero_add,coordinate_zero,id_eq]
  cases p using OnePoint.rec with
  | coe y =>
    refine ⟨id,_,rfl,hasFDerivAt_id _,by rw [jacobian_id]; exact one_pos,?_⟩
    exact Eventually.of_forall fun z => by simp only [coordinate_finite,add_assoc,id_eq]
  | infty =>
    have e : x + (0:ℂ) ≠ 0 := by rwa [add_zero]
    have k : HasDerivAt (fun z : ℂ => (x+z)⁻¹ - x⁻¹) (-1/(x+0)^2) 0 :=
      (((hasDerivAt_id' (0:ℂ)).const_add x).inv e).sub_const _
    refine ⟨fun z => (x+z)⁻¹-x⁻¹,_,by simp,k.hasFDerivAt.restrictScalars ℝ,
      jacobian_scalar (div_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero _ e))
        (fun _ => rfl),?_⟩
    have h : ContinuousAt (fun z : ℂ => x+z) 0 := continuousAt_const.add continuousAt_id
    filter_upwards [h.eventually_ne e] with z hz
    change reciprocal (x+z) = coordinate (reciprocal x) ((x+z)⁻¹-x⁻¹)
    rw [reciprocal_of_ne hz,reciprocal_of_ne hx,coordinate_finite,add_sub_cancel]

theorem sign_cancel {L M A B : Matrix}
    (ha : 0 < jacobian A) (hb : 0 < jacobian B) (eq : L.comp A = B.comp M) :
    0 < jacobian L ↔ 0 < jacobian M := by
  have e := congrArg jacobian eq
  rw [jacobian_comp,jacobian_comp] at e
  rw [← mul_pos_iff_of_pos_right ha,e,mul_pos_iff_of_pos_left hb]

end Smooth
end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
