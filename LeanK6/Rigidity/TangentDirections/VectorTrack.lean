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

public import LeanK6.Rigidity.TangentDirections.MarkedVector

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

def Models (x y : ℂ) (F : I → Ambient) (u : LocalFamily) : Prop :=
  ∀ s : I, ∀ᶠ q in 𝓝 (s,(0 : ℂ)),
    F q.1 (x+q.2 : ℂ) = (↑(y+u q.1 q.2) : TwoSphere)

def FollowsVector (x y : ℂ) (F : I → Ambient) : Prop :=
  ∃ u : LocalFamily, Family u ∧ Models x y F u

variable {x y z : ℂ} {f : Ambient} {F G : I → Ambient} {u : LocalFamily}

theorem Models.slice (h : Models x y F u) (hu : Family u) (t : I) :
    Coordinates x y (F t) (u t) := by
  refine ⟨hu.origin _,?_⟩
  have hc : Continuous (fun d : ℂ => (t,d)) := continuous_const.prodMk continuous_id
  exact (hc.continuousAt (x := 0)).tendsto.eventually (h t)

namespace FollowsVector

theorem at_time (h : FollowsVector x y F) (t : I) : Carries x y (F t) := by
  obtain ⟨u,hu,n⟩ := h
  exact ⟨u t,n.slice hu t,_,((hu.at_zero t).slice.differentiableAt one_ne_zero).hasFDerivAt,
    hu.positive t⟩

theorem of_const (hf : Smooth.Global f) (h : Carries x y f) :
    FollowsVector x y (fun _ => f) := by
  obtain ⟨u,hu,L,hd,hL⟩ := h
  have hc : ContDiffAt ℝ 1 u 0 := (hu.smooth hf).self_of_nhds.of_le (by simp)
  refine ⟨fun _ => u, Family.constant hu.origin hc (by rwa [hd.fderiv]),fun s => ?_⟩
  exact (continuousAt_snd (p := (s,(0 : ℂ)))).tendsto.eventually hu.near

theorem pull (h : FollowsVector x y F) {r : I → I} (hr : Continuous r) :
    FollowsVector x y (F ∘ r) := by
  obtain ⟨u,hu,n⟩ := h
  refine ⟨fun t => u (r t),hu.pull hr,fun s => ?_⟩
  have hb : Continuous (fun q : I × ℂ => (r q.1,q.2)) :=
    (hr.comp continuous_fst).prodMk continuous_snd
  exact (hb.continuousAt (x := (s,0))).tendsto.eventually (n (r s))

theorem compose (h : FollowsVector y z F) (k : FollowsVector x y G) :
    FollowsVector x z (fun t => F t * G t) := by
  obtain ⟨u,hu,a⟩ := h
  obtain ⟨v,hv,b⟩ := k
  refine ⟨fun t => u t ∘ v t,hu.compose hv,fun s => ?_⟩
  filter_upwards [b s,(hv.tends s).eventually (a s)] with q he hk
  rw [Homeomorph.mul_apply,he]
  exact hk

end FollowsVector

variable {α : Type*} (p : List α)

abbrev location (i : Fin p.length) := center (Special.affineSource p) i

theorem initial_vector (i : Fin p.length) :
    tangent (Special.affineSource p) i = Complex.I := rfl

def Marked (π : young p.get) (f : Ambient) : Prop :=
  ∀ i, Carries (location p i) (location p (π.val i)) f

structure MarkedTrack (π : young p.get) (F : I → Ambient) : Prop where
  joint : Continuous fun q : I × TwoSphere => F q.1 q.2
  vectors : ∀ i, FollowsVector (location p i) (location p (π.val i)) F

variable {p} {π τ : young p.get} {g : Ambient}

theorem Marked.id (p : List α) : Marked p 1 1 := fun _ => Carries.identity _

theorem Marked.mul (h : Marked p π f) (k : Marked p τ g) : Marked p (π*τ) (f*g) :=
  fun i => (h (τ.val i)).compose (k i)

theorem Marked.inv (h : Marked p π f) (hf : Smooth.Diffeo f) : Marked p π⁻¹ f⁻¹ := by
  intro i
  have e := (h (π.val.symm i)).inverse hf
  rw [Equiv.apply_symm_apply] at e
  exact e

theorem Marked.unique (h : Marked p π f) (k : Marked p τ f) : π = τ :=
  Subtype.ext (Equiv.Perm.ext fun i => (Special.affineSource p).1.property
    (OnePoint.coe_injective ((h i).mark.symm.trans (k i).mark)))

namespace MarkedTrack

theorem at_time (h : MarkedTrack p π F) (t : I) : Marked p π (F t) :=
  fun i => (h.vectors i).at_time t

theorem constant (h : Marked p π f) (hf : Smooth.Diffeo f) :
    MarkedTrack p π (fun _ => f) :=
  ⟨f.continuous.comp continuous_snd,fun i => FollowsVector.of_const hf.forward (h i)⟩

theorem mul (h : MarkedTrack p π F) (k : MarkedTrack p τ G) :
    MarkedTrack p (π*τ) (fun t => F t * G t) :=
  ⟨h.joint.comp (continuous_fst.prodMk k.joint),
    fun i => (h.vectors (τ.val i)).compose (k.vectors i)⟩

theorem reverse (h : MarkedTrack p π F) : MarkedTrack p π (F ∘ unitInterval.symm) :=
  ⟨h.joint.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd),
    fun i => (h.vectors i).pull unitInterval.continuous_symm⟩

end MarkedTrack

end Tangent

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
