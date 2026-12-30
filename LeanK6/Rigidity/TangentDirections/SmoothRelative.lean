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

public import LeanK6.Rigidity.TangentDirections.SpherePuncture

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

open Tangent

variable {α : Type*} (p : List α)

def smoothRelative (π : young p.get) (f g : Ambient) : Prop :=
  ∃ F : I → Ambient, F 0 = f ∧ F 1 = g ∧ Smooth.Joint F ∧
    (∀ t, Smooth.Diffeo (F t)) ∧ ∀ t, Smooth.Framing p π (F t)

namespace smoothRelative

variable {π τ : young p.get} {f g a b : Ambient}

theorem tangent (h : smoothRelative p π f g) : tangentRelative p π f g := by
  obtain ⟨F,rfl,rfl,u,d,m⟩ := h
  exact ⟨F,rfl,rfl,u.track (fun t => (Smooth.framing_iff p (d t)).mp (m t))⟩

theorem refl (h : Marked p π f) (hf : Smooth.Diffeo f) : smoothRelative p π f f :=
  ⟨fun _ => f,rfl,rfl,Smooth.Joint.constant hf.forward,fun _ => hf,
    fun _ => (Smooth.framing_iff p hf).mpr h⟩

theorem symm (h : smoothRelative p π f g) : smoothRelative p π g f := by
  obtain ⟨F,rfl,rfl,u,d,m⟩ := h
  exact ⟨F ∘ unitInterval.symm,by simp,by simp,u.reverse,fun _ => d _,fun _ => m _⟩

theorem mul (h : smoothRelative p π f g) (k : smoothRelative p τ a b) :
    smoothRelative p (π*τ) (f*a) (g*b) := by
  obtain ⟨F,rfl,rfl,u,d,m⟩ := h
  obtain ⟨G,rfl,rfl,v,e,n⟩ := k
  exact ⟨_,rfl,rfl,u.comp v,fun t => (d t).comp (e t),fun t => (m t).mul (n t) (d t) (e t)⟩

theorem inv (h : smoothRelative p π f g) : smoothRelative p π⁻¹ f⁻¹ g⁻¹ := by
  obtain ⟨F,rfl,rfl,u,d,m⟩ := h
  exact ⟨_,rfl,rfl,u.inverse d,fun t => (d t).inv,fun t => (m t).inv (d t)⟩

theorem of_vectors {F : I → Ambient} (u : Smooth.Joint F) (d : ∀ t, Smooth.Diffeo (F t))
    (e : F 0 = 1) (l : F 1 = f)
    (v : ∀ t i, Smooth.Pushes (location p i) (location p i) Complex.I Complex.I (F t)) :
    smoothRelative p 1 1 f :=
  ⟨F,e,l,u,d,fun t => (Smooth.framing_iff p (d t)).mpr
    (fun i => u.carries d e (fun s => v s i) t)⟩

theorem straighten (hf : Smooth.Diffeo f) (h : Marked p π f) :
    ∃ k : Ambient, smoothRelative p 1 1 k ∧ Smooth.Diffeo k ∧
      AffineAt (Special.affineSource p) (target p π) (f*k) := by
  obtain ⟨H,_,d,h₀,a,b⟩ := straighten_representative hf h one_pos
  obtain ⟨A,c,y⟩ := PlaneFlow.marked_lift H (d 1) h₀ a
  exact ⟨_,of_vectors p c.joint c.diffeo c.zero y c.pushes,(d 1).inv,b⟩

theorem kernel (hn : 0 < p.length) (hf : Smooth.Diffeo f)
    (h : tangentRelative p 1 f 1) : smoothRelative p 1 f 1 := by
  obtain ⟨k,u,hd,a⟩ := straighten p hf (h.first p)
  have e := h.mul p ((u.symm p).tangent p)
  rw [one_mul,one_mul] at e
  have r := relative_of_tangent e a (AffineAt.refl _)
  obtain ⟨A,j,d,e₀,e₁,b⟩ := Smooth.affine_lift hn (hf.comp hd) r
  have w := (of_vectors p j d e₀ e₁ b).mul p (u.inv p)
  rw [inv_one,one_mul,inv_one,one_mul,mul_inv_cancel_right] at w
  exact w.symm p

theorem of_tangent (hn : 0 < p.length) (hf : Smooth.Diffeo f) (hg : Smooth.Diffeo g)
    (h : tangentRelative p π f g) : smoothRelative p π f g := by
  have a := h.first p
  have e := (tangentRelative.refl p (a.inv hf) hf.inv).mul p (h.symm p)
  rw [inv_mul_cancel,inv_mul_cancel] at e
  have k := kernel p hn (hf.inv.comp hg) e
  have s := (refl p a hf).mul p (k.symm p)
  rwa [mul_one,mul_one,mul_inv_cancel_left] at s

end smoothRelative

theorem smooth_relative_iff (hn : 0 < p.length)
    {π : young p.get} {f g : Ambient} (hf : Smooth.Diffeo f) (hg : Smooth.Diffeo g) :
    smoothRelative p π f g ↔ tangentRelative p π f g :=
  ⟨smoothRelative.tangent p,smoothRelative.of_tangent p hn hf hg⟩

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
