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

variable {x y z : ℂ} {f g : Ambient} {u v : ℂ → ℂ}

structure Coordinates (x y : ℂ) (f : Ambient) (u : ℂ → ℂ) : Prop where
  origin : u 0 = 0
  near : ∀ᶠ d in 𝓝 (0 : ℂ), f (x+d : ℂ) = (↑(y+u d) : TwoSphere)

namespace Coordinates

theorem mark (h : Coordinates x y f u) : f x = (y : TwoSphere) := by
  simpa only [h.origin,add_zero] using h.near.self_of_nhds

theorem same (h : Coordinates x y f u) (k : Coordinates x y f v) : u =ᶠ[𝓝 0] v := by
  filter_upwards [h.near,k.near] with d hu hv
  exact add_left_cancel (OnePoint.coe_injective (hu.symm.trans hv))

theorem identity (x : ℂ) : Coordinates x x 1 id := ⟨rfl,Eventually.of_forall fun _ => rfl⟩

theorem compose (h : Coordinates y z f u) (k : Coordinates x y g v)
    (hc : ContinuousAt v 0) : Coordinates x z (f*g) (u ∘ v) := by
  refine ⟨by rw [Function.comp_apply,k.origin,h.origin],?_⟩
  have hv : Tendsto v (𝓝 0) (𝓝 0) := by simpa only [k.origin] using hc.tendsto
  filter_upwards [k.near,hv.eventually h.near] with d hd he
  rw [Homeomorph.mul_apply,hd,he,Function.comp_apply]

theorem derivative_comp (k : Coordinates x y g v)
    {L M : Matrix} (hu : HasFDerivAt u L 0) (hv : HasFDerivAt v M 0) :
    HasFDerivAt (u ∘ v) (L.comp M) 0 := by
  have e : HasFDerivAt u L (v 0) := by rw [k.origin]; exact hu
  exact e.comp _ hv

theorem smooth (h : Coordinates x y f u) (hf : Smooth.Global f) :
    ∀ᶠ d in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ u d := by
  filter_upwards [h.near.eventually_nhds] with d hd
  obtain ⟨w,hw,k⟩ := hf (x+d : ℂ)
  have hv : ContDiffAt ℝ ∞ (fun z : ℂ => z-d) d := contDiffAt_id.sub contDiffAt_const
  have hw' : ContDiffAt ℝ ∞ w (d-d) := by rwa [sub_self]
  have he : Tendsto (fun z => z-d) (𝓝 d) (𝓝 0) := by
    simpa only [sub_self] using hv.continuousAt.tendsto
  apply (contDiffAt_const (c := u d) |>.add
    (hw'.comp (f := fun z => z-d) _ hv)).congr_of_eventuallyEq
  filter_upwards [hd,he.eventually k] with a ha hq
  change f (Smooth.coordinate (x+d : ℂ) (a-d)) =
    Smooth.coordinate (f (x+d : ℂ)) (w (a-d)) at hq
  rw [Smooth.coordinate_finite,add_assoc,add_sub_cancel,ha,hd.self_of_nhds,
    Smooth.coordinate_finite,add_assoc] at hq
  exact add_left_cancel (OnePoint.coe_injective hq)

theorem of_smooth (h : f x = (y : TwoSphere)) (hf : Smooth.Global f) :
    ∃ u, Coordinates x y f u ∧ ContDiffAt ℝ ∞ u 0 := by
  obtain ⟨u,hc,k⟩ := hf x
  rw [h] at k
  refine ⟨u,⟨?_,k⟩,hc⟩
  have e := k.self_of_nhds
  rw [Smooth.coordinate_finite,add_zero,h,Smooth.coordinate_finite] at e
  exact add_left_cancel ((add_zero y).trans (OnePoint.coe_injective e)).symm

end Coordinates

def Carries (x y : ℂ) (f : Ambient) : Prop :=
  ∃ u : ℂ → ℂ, Coordinates x y f u ∧ ∃ L : Matrix, HasFDerivAt u L 0 ∧ oriented L

namespace Carries

theorem mark (h : Carries x y f) : f x = (y : TwoSphere) := by
  obtain ⟨_,h,_⟩ := h
  exact h.mark

theorem identity (x : ℂ) : Carries x x 1 :=
  ⟨id,Coordinates.identity x,_,hasFDerivAt_id _,oriented.id⟩

theorem translate (h : Coordinates x y f id) : Carries x y f :=
  ⟨id,h,_,hasFDerivAt_id _,oriented.id⟩

theorem compose (h : Carries y z f) (k : Carries x y g) : Carries x z (f*g) := by
  obtain ⟨u,a,L,hu,hl⟩ := h
  obtain ⟨v,b,M,hv,hm⟩ := k
  exact ⟨u ∘ v,a.compose b hv.continuousAt,_,b.derivative_comp hu hv,hl.comp hm⟩

theorem inverse (h : Carries x y f) (hf : Smooth.Diffeo f) : Carries y x f⁻¹ := by
  obtain ⟨v,b,kv⟩ := Coordinates.of_smooth (f := f⁻¹)
    (f.symm_apply_eq.mpr h.mark.symm) hf.backward
  obtain ⟨u,a,L,hu,hl⟩ := h
  have hv := (kv.differentiableAt (by simp)).hasFDerivAt
  refine ⟨v,b,_,hv,hl.inverse ?_ ?_⟩
  · have e := b.compose a hu.continuousAt
    rw [inv_mul_cancel] at e
    have c := (a.derivative_comp hv hu).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq (e.same (Coordinates.identity _)))
    exact fun z => congrArg (fun A : Matrix => A z) c
  have e := a.compose b hv.continuousAt
  rw [mul_inv_cancel] at e
  have c := (b.derivative_comp hu hv).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq (e.same (Coordinates.identity _)))
  exact fun z => congrArg (fun A : Matrix => A z) c

end Carries

end Tangent

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
