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

public import LeanK6.Rigidity.TangentDirections.SphereJoint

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
open scoped Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

namespace Smooth

namespace Joint

open Tangent

def read (x : TwoSphere) : ℂ :=
  OnePoint.rec (C := fun _ : TwoSphere => ℂ) 0 id x

def model (F : I → Ambient) (x y : ℂ) : LocalFamily :=
  fun t d => read ((coordinate y).symm (F t (coordinate x d)))

variable {F : I → Ambient} {x y : ℂ}

theorem local_model (h : Joint F) (e : ∀ t, F t x = (y:TwoSphere)) (t : I) :
    ∃ u : ℝ × ℂ → ℂ, ContDiffAt ℝ ∞ u ((t:ℝ),0) ∧
      ∀ᶠ q : I × ℂ in 𝓝 (t,0), model F x y q.1 q.2 = u ((q.1:ℝ),q.2) ∧
        F q.1 (x+q.2 : ℂ) = (↑(y+model F x y q.1 q.2) : TwoSphere) := by
  obtain ⟨u,c,g⟩ := h t x
  rw [e] at g
  refine ⟨u,c,?_⟩
  filter_upwards [g] with q hq
  have a : model F x y q.1 q.2 = u ((q.1:ℝ),q.2) := by
    rw [model,hq,Homeomorph.symm_apply_apply]
    rfl
  exact ⟨a,by rw [a]; exact hq⟩

theorem models (h : Joint F) (e : ∀ t, F t x = (y:TwoSphere)) :
    Models x y F (model F x y) := by
  intro t
  obtain ⟨u,_,d⟩ := h.local_model e t
  exact d.mono fun q hq => hq.2

theorem canonical (h : Joint F) (e : ∀ t, F t x = (y:TwoSphere)) (t : I) :
    Coordinates x y (F t) (model F x y t) := by
  refine ⟨?_,((continuous_const (y := t)).prodMk continuous_id).continuousAt.tendsto.eventually
    (h.models e t)⟩
  rw [model,coordinate_zero,e]
  have d : (coordinate y).symm y = ((0:ℂ):TwoSphere) :=
    (coordinate y).symm_apply_eq.mpr (coordinate_zero _).symm
  rw [d]
  rfl

def parameter (q : I × ℂ) : ℝ × ℂ := (q.1,q.2)

theorem parameter_continuous : Continuous parameter := continuous_fst.subtypeVal.prodMk continuous_snd

theorem regularAt {v : LocalFamily} {u : ℝ × ℂ → ℂ} {q : I × ℂ}
    (c : ContDiffAt ℝ 1 u (parameter q))
    (a : ∀ᶠ p in 𝓝 q, v p.1 p.2 = u (parameter p)) : RegularAt v q := by
  have e (p : I × ℂ) (hp : ∀ᶠ r in 𝓝 p, v r.1 r.2 = u (parameter r)) :
      v p.1 =ᶠ[𝓝 p.2] (fun d => u ((p.1:ℝ),d)) :=
    (((continuous_const (y := p.1)).prodMk continuous_id).continuousAt (x := p.2)).tendsto.eventually hp
  refine ⟨(c.continuousAt.comp parameter_continuous.continuousAt).congr_of_eventuallyEq a,
    (c.fun_comp (f := fun d => ((q.1:ℝ),d)) q.2
      (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq (e q a),?_⟩
  have d : ContinuousAt (fun p => (fderiv ℝ u (parameter p)).comp
      (ContinuousLinearMap.inr ℝ ℝ ℂ)) q :=
    ((c.continuousAt_fderiv one_ne_zero).comp parameter_continuous.continuousAt).clm_comp
      continuousAt_const
  apply d.congr_of_eventuallyEq
  filter_upwards [a.eventually_nhds,
    parameter_continuous.continuousAt.tendsto.eventually (c.eventually (by simp))] with p hp cp
  exact (e p hp).fderiv_eq.trans (((cp.differentiableAt one_ne_zero).hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right (p.1:ℝ) p.2)).fderiv)

theorem regular (h : Joint F) (e : ∀ t, F t x = (y:TwoSphere)) (t : I) :
    ∀ᶠ q in 𝓝 (t,(0:ℂ)), RegularAt (model F x y) q := by
  obtain ⟨u,c,k⟩ := h.local_model e t
  have d : ContDiffAt ℝ 1 u (parameter (t,0)) := c.of_le (by simp)
  filter_upwards [k.eventually_nhds,
    parameter_continuous.continuousAt.tendsto.eventually (d.eventually (by simp))] with p hp cp
  exact regularAt cp (hp.mono fun q hq => hq.1)

theorem follows (h : Joint F) (a : ∀ t, Carries x y (F t)) : FollowsVector x y F := by
  have e := fun t => (a t).mark
  refine ⟨model F x y,⟨fun t => (h.canonical e t).origin,?_,h.regular e⟩,h.models e⟩
  intro t
  obtain ⟨u,k,L,d,b⟩ := a t
  rwa [((h.canonical e t).same k).fderiv_eq,d.fderiv]

theorem track {α : Type*} {p : List α} {π : young p.get} (h : Joint F)
    (a : ∀ t, Marked p π (F t)) : MarkedTrack p π F :=
  ⟨h.continuous,fun i => h.follows fun t => a t i⟩

end Joint

end Smooth

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
