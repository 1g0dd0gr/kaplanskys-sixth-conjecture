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

public import LeanK6.Rigidity.Cohomology.Sphere.SphereComparison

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
open scoped Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

namespace Tangent

open Differential

def oriented (L : Matrix) : Prop := L Complex.I = Complex.I ∧ 0 < (L 1).re

def axis (u : ℂ) : Matrix :=
  ContinuousLinearMap.id ℝ ℂ + Complex.reCLM.smulRight (u - 1)

theorem axis_apply (u z : ℂ) : axis u z = z + z.re • (u - 1) := rfl

theorem axis_continuous : Continuous axis :=
  continuous_const.add (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℂ ℂ) Complex.reCLM).continuous.comp
    (continuous_id.sub continuous_const))

theorem axis_one (z : ℂ) : axis 1 z = z := by simp [axis_apply]

theorem axis_real (u z : ℂ) : (axis u z).re = z.re * u.re := by
  simp only [axis_apply,Complex.real_smul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.sub_re,Complex.one_re]
  ring

theorem axis_column (u : ℂ) : axis u 1 = u := by simp [axis_apply]

theorem axis_imag (u : ℂ) : axis u Complex.I = Complex.I := by simp [axis_apply]

theorem axis_oriented {u : ℂ} (h : 0 < u.re) : oriented (axis u) :=
  ⟨axis_imag u,by rwa [axis_column]⟩

theorem axis_eq {L : Matrix} (h : L Complex.I = Complex.I) : axis (L 1) = L := by
  apply ContinuousLinearMap.ext
  intro z
  have e : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  calc
    _ = (z.re • (1 : ℂ) + z.im • Complex.I) + z.re • (L 1 - 1) := by rw [e,axis_apply]
    _ = z.re • L 1 + z.im • L Complex.I := by rw [h,smul_sub]; abel
    _ = L z := by rw [←map_smul,←map_smul,←map_add,e]

theorem oriented.re_component {L : Matrix} (h : oriented L) (z : ℂ) :
    (L z).re = z.re * (L 1).re := by
  simpa only [axis_eq h.1] using axis_real (L 1) z

theorem oriented.id : oriented (ContinuousLinearMap.id ℝ ℂ) :=
  ⟨rfl,show 0 < (1 : ℂ).re by simp⟩

theorem oriented.comp {L M : Matrix} (h : oriented L) (k : oriented M) :
    oriented (L.comp M) := by
  refine ⟨?_,?_⟩
  · rw [ContinuousLinearMap.comp_apply,k.1,h.1]
  rw [ContinuousLinearMap.comp_apply,h.re_component]
  exact mul_pos k.2 h.2

theorem oriented.inverse {L M : Matrix} (h : oriented L)
    (e : ∀ z, M (L z) = z) (g : ∀ z, L (M z) = z) : oriented M := by
  refine ⟨by simpa only [h.1] using e Complex.I,?_⟩
  have f := h.re_component (M 1)
  rw [g,Complex.one_re] at f
  exact pos_of_mul_pos_left (by rw [←f]; exact one_pos) h.2.le

def increment (u v : ℂ) := (u.re)⁻¹ • (v - u)

theorem axis_step {u : ℂ} (hu : 0 < u.re) (v z : ℂ) :
    axis u z + (axis u z).re • increment u v = axis v z := by
  rw [axis_real,increment,smul_smul,mul_assoc,mul_inv_cancel₀ hu.ne',mul_one,axis_apply,
    axis_apply,add_assoc,← smul_add]
  congr 2
  abel

theorem axis_change {u : ℂ} (hu : 0 < u.re) (v z : ℂ) :
    axis (1 + increment u v) (axis u z) = axis v z := by
  rw [axis_apply,add_sub_cancel_left,axis_step hu]

def back (u : ℂ) : Matrix := axis (1 + increment u 1)

theorem back_axis {u : ℂ} (hu : 0 < u.re) (z : ℂ) : back u (axis u z) = z := by
  rw [back,axis_change hu,axis_one]

theorem axis_back {u : ℂ} (hu : 0 < u.re) (z : ℂ) : axis u (back u z) = z := by
  have h : Function.Injective (axis u) := Function.LeftInverse.injective (back_axis hu)
  obtain ⟨w,rfl⟩ := (LinearEquiv.ofInjectiveEndo (axis u).toLinearMap h).surjective z
  change axis u (back u (axis u w)) = axis u w
  rw [back_axis hu]

theorem back_continuous {S : Type*} [TopologicalSpace S] {u : S → ℂ}
    (hc : Continuous u) (hp : ∀ s, 0 < (u s).re) :
    Continuous fun s => back (u s) :=
  axis_continuous.comp (continuous_const.add ((hc.re.inv₀ fun s => (hp s).ne').smul
    (continuous_const.sub hc)))

end Tangent

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
