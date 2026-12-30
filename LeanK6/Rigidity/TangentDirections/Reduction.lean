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

public import LeanK6.Rigidity.TangentDirections.Families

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

def column (u : LocalFamily) (s : I) := fderiv ℝ (u s) 0 1

def remainder (u : LocalFamily) : LocalFamily :=
  fun s => (⇑(back (column u s)) ∘ u s) - id

def Static (u : LocalFamily) (s : I) : Prop := u s =ᶠ[𝓝 0] id

def StaticEnds (u : LocalFamily) (F : PlaneFamily I) : Prop :=
  ∀ s, s = 0 ∨ s = 1 → Static u s → ∀ z, F.move s z = z

variable {u : LocalFamily} {s : I}

theorem remainder_apply (u : LocalFamily) (t : I) (z : ℂ) :
    remainder u t z = back (column u t) (u t z) - z := rfl

theorem Static.column_eq (h : Static u s) : column u s = 1 := by
  rw [column,Filter.EventuallyEq.fderiv_eq h,fderiv_id]
  rfl

theorem Static.vanishing (h : Static u s) :
    ∀ᶠ z in 𝓝 (0 : ℂ), remainder u s z = 0 := by
  filter_upwards [h] with z hz
  rw [remainder_apply,hz,h.column_eq,id_eq,back]
  simp [increment,axis_one]

theorem remainder_deriv {q : I × ℂ} (hq : RegularAt u q) :
    derivative (remainder u) q =
      ((back (column u q.1)).comp (derivative u q)) - ContinuousLinearMap.id ℝ ℂ :=
  (((back (column u q.1)).hasFDerivAt.comp q.2
    (hq.slice.differentiableAt one_ne_zero).hasFDerivAt).sub (hasFDerivAt_id _)).fderiv

namespace Family

variable (h : Family u)
include h

theorem column_pos (t : I) : 0 < (column u t).re := (h.positive t).2

theorem origin_remainder (t : I) : remainder u t 0 = 0 := by
  rw [remainder_apply,h.origin,map_zero,sub_zero]

theorem normalized (s : I) (z : ℂ) :
    axis (column u s) (z + remainder u s z) = u s z := by
  rw [remainder_apply,add_sub_cancel,axis_back (h.column_pos s)]

theorem flat (s : I) : derivative (remainder u) (s,0) = 0 := by
  rw [remainder_deriv (h.at_zero s),sub_eq_zero]
  apply ContinuousLinearMap.ext
  intro z
  change back (column u s) (fderiv ℝ (u s) 0 z) = z
  have e : axis (column u s) = fderiv ℝ (u s) 0 := axis_eq (h.positive s).1
  rw [← e,back_axis (h.column_pos s)]

theorem regular_remainder (s : I) :
    ∀ᶠ q in 𝓝 (s,(0 : ℂ)), RegularAt (remainder u) q := by
  have hb : Continuous fun q : I × ℂ => back (column u q.1) :=
    (back_continuous h.columns h.column_pos).comp continuous_fst
  filter_upwards [(h.regular s).eventually_nhds] with q hq
  have hv := hq.self_of_nhds
  refine ⟨(hb.continuousAt.clm_apply hv.joint).sub continuousAt_snd,
    ((back _).contDiff.contDiffAt.comp (f := u q.1) _ hv.slice).sub contDiffAt_id,?_⟩
  apply ((hb.continuousAt.clm_comp hv.variation).sub
    (continuousAt_const (y := ContinuousLinearMap.id ℝ ℂ))).congr_of_eventuallyEq
  filter_upwards [hq] with t ht
  exact remainder_deriv ht

theorem small_remainder (s : I) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 (s,(0:ℂ)), ‖derivative (remainder u) q‖ < ε := by
  have c := (h.regular_remainder s).self_of_nhds.variation.norm
  exact c.eventually (gt_mem_nhds (by simpa only [h.flat,norm_zero] using hε))

end Family

theorem SmoothNear.remainder_smooth (h : SmoothNear u) : SmoothNear (remainder u) := by
  intro s
  filter_upwards [h s] with q hq
  exact ((back _).contDiff.contDiffAt.comp (f := u q.1) _ hq).sub contDiffAt_id

end Tangent

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
