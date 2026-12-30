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

public import LeanK6.Rigidity.TangentDirections.Derivative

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

abbrev LocalFamily := I → ℂ → ℂ

def derivative (u : LocalFamily) (q : I × ℂ) : Matrix := fderiv ℝ (u q.1) q.2

structure RegularAt (u : LocalFamily) (q : I × ℂ) : Prop where
  joint : ContinuousAt (Function.uncurry u) q
  slice : ContDiffAt ℝ 1 (u q.1) q.2
  variation : ContinuousAt (derivative u) q

structure Family (u : LocalFamily) : Prop where
  origin : ∀ t, u t 0 = 0
  positive : ∀ t, oriented (fderiv ℝ (u t) 0)
  regular : ∀ t, ∀ᶠ q in 𝓝 (t, (0 : ℂ)), RegularAt u q

def SmoothNear (u : LocalFamily) : Prop :=
  ∀ t : I, ∀ᶠ q in 𝓝 (t, (0 : ℂ)), ContDiffAt ℝ ∞ (u q.1) q.2

def transport (u : LocalFamily) (q : I × ℂ) : I × ℂ := (q.1,u q.1 q.2)

namespace Family

variable {u v : LocalFamily}

theorem at_zero (h : Family u) (t : I) : RegularAt u (t,0) :=
  (h.regular t).self_of_nhds

theorem tends (h : Family u) (t : I) :
    Tendsto (transport u) (𝓝 (t,0)) (𝓝 (t,0)) := by
  have k : ContinuousAt (transport u) (t,0) := continuousAt_fst.prodMk (h.at_zero t).joint
  simpa only [transport, h.origin] using k.tendsto

theorem columns (h : Family u) :
    Continuous fun t => fderiv ℝ (u t) 0 1 := by
  have h₀ : Continuous fun t => fderiv ℝ (u t) 0 := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (h.at_zero t).variation.comp (f := fun s => (s,(0:ℂ)))
      (continuousAt_id.prodMk continuousAt_const)
  exact h₀.clm_apply continuous_const

theorem constant {v : ℂ → ℂ} (hv : v 0 = 0) (hc : ContDiffAt ℝ 1 v 0)
    (hp : oriented (fderiv ℝ v 0)) : Family (fun _ => v) := by
  refine ⟨fun _ => hv,fun _ => hp,fun t => ?_⟩
  filter_upwards [continuousAt_snd.tendsto.eventually (hc.eventually (by simp))] with q hq
  exact ⟨hq.continuousAt.comp continuousAt_snd,hq,
    (hq.continuousAt_fderiv one_ne_zero).comp continuousAt_snd⟩

theorem identity : Family (fun _ => id) :=
  constant rfl contDiffAt_id (by rw [fderiv_id]; exact oriented.id)

theorem pull (h : Family u) {r : I → I} (hr : Continuous r) :
    Family (fun t => u (r t)) := by
  refine ⟨fun t => h.origin _,fun t => h.positive _,fun t => ?_⟩
  let b (q : I × ℂ) := (r q.1,q.2)
  have hb : Continuous b := (hr.comp continuous_fst).prodMk continuous_snd
  filter_upwards [(hb.continuousAt (x := (t,0))).tendsto.eventually (h.regular (r t))] with q hq
  exact ⟨hq.joint.comp (f := b) hb.continuousAt,hq.slice,
    hq.variation.comp (f := b) hb.continuousAt⟩

theorem compose (h : Family u) (k : Family v) :
    Family (fun t => u t ∘ v t) := by
  refine ⟨fun t => by rw [Function.comp_apply,k.origin,h.origin],fun t => ?_,fun t => ?_⟩
  · have hh : ContDiffAt ℝ 1 (u t) (v t 0) := by rw [k.origin]; exact (h.at_zero t).slice
    rw [fderiv_comp _ (hh.differentiableAt one_ne_zero)
      ((k.at_zero t).slice.differentiableAt one_ne_zero),k.origin]
    exact (h.positive t).comp (k.positive t)
  have hq := (k.regular t).and ((k.tends t).eventually (h.regular t))
  filter_upwards [hq.eventually_nhds] with q e
  obtain ⟨a,b⟩ := e.self_of_nhds
  have hb : ContinuousAt (transport v) q := continuousAt_fst.prodMk a.joint
  refine ⟨b.joint.comp hb,b.slice.comp (f := v q.1) q.2 a.slice,?_⟩
  apply ((b.variation.comp hb).clm_comp a.variation).congr_of_eventuallyEq
  filter_upwards [e] with w hw
  exact fderiv_comp (f := v w.1) w.2 (hw.2.slice.differentiableAt one_ne_zero)
    (hw.1.slice.differentiableAt one_ne_zero)

end Family

end Tangent

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
