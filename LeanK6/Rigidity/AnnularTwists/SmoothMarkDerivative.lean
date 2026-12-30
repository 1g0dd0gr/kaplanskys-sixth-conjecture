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

namespace SmoothRotation

open Tangent Differential

def divide (v : I → ℂ) (U : LocalFamily) : LocalFamily :=
  fun t z => (v t)⁻¹ * U t z

variable {v : I → ℂ} {U : LocalFamily}

theorem divide_differential (v : I → ℂ) {q : I × ℂ} (h : RegularAt U q) :
    derivative (divide v U) q =
      (ContinuousLinearMap.mul ℝ ℂ (v q.1)⁻¹).comp (derivative U q) :=
  ((ContinuousLinearMap.mul ℝ ℂ (v q.1)⁻¹).hasFDerivAt.comp q.2
    (h.slice.differentiableAt one_ne_zero).hasFDerivAt).fderiv

theorem divide_regular (c : Continuous v) (n : ∀ t, v t ≠ 0)
    (k : ∀ t, ∀ᶠ q in 𝓝 (t,(0:ℂ)), RegularAt U q) (t : I) :
    ∀ᶠ q in 𝓝 (t,(0:ℂ)), RegularAt (divide v U) q := by
  have b : Continuous (fun q : I × ℂ => (v q.1)⁻¹) :=
    (c.comp continuous_fst).inv₀ fun q => n q.1
  filter_upwards [(k t).eventually_nhds] with q hq
  have e := hq.self_of_nhds
  refine ⟨b.continuousAt.mul e.joint,contDiffAt_const.mul e.slice,?_⟩
  apply (((ContinuousLinearMap.mul ℝ ℂ).continuous.comp b).continuousAt.clm_comp
    e.variation).congr_of_eventuallyEq
  exact hq.mono fun _ a => divide_differential _ a

variable {F K : I → Ambient} {x : ℂ}

theorem cancel_models (n : ∀ t, v t ≠ 0) (a : Family (divide v U))
    (h : Models x x F U) (k : Models x x K (fun t d => v t * d)) :
    Models x x (fun t => (K t)⁻¹ * F t) (divide v U) := by
  intro t
  filter_upwards [h t,(a.tends t).eventually (k t)] with q hq kq
  change (K q.1).symm (F q.1 (x+q.2 : ℂ)) = ((x+divide v U q.1 q.2 : ℂ):TwoSphere)
  apply (K q.1).symm_apply_eq.mpr
  change K q.1 (x+divide v U q.1 q.2 : ℂ) = ((x+v q.1 * divide v U q.1 q.2 : ℂ):TwoSphere) at kq
  rw [hq,kq,divide,mul_inv_cancel_left₀ (n _)]

theorem divide_family (c : Continuous v) (n : ∀ t, v t ≠ 0)
    (s : Smooth.Joint F) (p : ∀ t, Smooth.Positive (F t))
    (a : ∀ t, Smooth.Pushes x x Complex.I (v t * Complex.I) (F t)) :
    Family (divide v (Smooth.Joint.model F x x)) := by
  let M := Smooth.Joint.model F x x
  let L (t : I) := fderiv ℝ (divide v M t) 0
  have e (t) := (a t).mark
  have b (t) := s.canonical e t
  have r (t) := (s.regular e t).self_of_nhds
  have k := divide_regular c n (s.regular e)
  have g (t) (w : ℂ) : L t w = (v t)⁻¹ * fderiv ℝ (M t) 0 w :=
    congrArg (fun A : Matrix => A w) (divide_differential v (r t))
  have fixed (t) : L t Complex.I = Complex.I := by
    obtain ⟨u,hu,N,hN,l⟩ := a t
    rw [g,show fderiv ℝ (M t) 0 = N from
      ((b t).same hu).fderiv_eq.trans hN.fderiv,l,inv_mul_cancel_left₀ (n t)]
  refine ⟨fun t => by simp only [divide,(b t).origin,mul_zero],fun t => ⟨fixed t,?_⟩,k⟩
  let C : Matrix := ContinuousLinearMap.mul ℝ ℂ (v t)⁻¹
  have hc := Smooth.jacobian_scalar (L := C) (inv_ne_zero (n t)) (fun w => mul_comm _ w)
  have u := (s.jet e t).positive_iff.mp (p t _)
  have l : L t = C.comp (fderiv ℝ (M t) 0) := divide_differential v (r t)
  have pos : 0 < Smooth.jacobian (L t) := by
    rw [l,Smooth.jacobian_comp]
    exact mul_pos hc u
  simpa only [Smooth.jacobian,fixed t,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero] using pos

end SmoothRotation

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
