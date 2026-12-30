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

public import LeanK6.Rigidity.TangentDirections.OrientationSphere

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

open Tangent

variable {α : Type*} (p : List α)

def tangentHomeos : Subgroup Ambient where
  carrier := {f | Smooth.Diffeo f ∧ ∃ π : young p.get, Smooth.Framing p π f}
  one_mem' := ⟨Smooth.Diffeo.refl,1,(Smooth.framing_iff p Smooth.Diffeo.refl).mpr (Marked.id p)⟩
  mul_mem' := by
    rintro f g ⟨hf,π,h⟩ ⟨hg,τ,k⟩
    exact ⟨hf.comp hg,π*τ,h.mul k hf hg⟩
  inv_mem' := by
    rintro f ⟨hf,π,h⟩
    exact ⟨hf.inv,π⁻¹,h.inv hf⟩

def tangentRelative (π : young p.get) (f g : Ambient) : Prop :=
  ∃ F : I → Ambient, F 0 = f ∧ F 1 = g ∧ MarkedTrack p π F

theorem tangentRelative.refl {π : young p.get} {f : Ambient}
    (h : Marked p π f) (hf : Smooth.Diffeo f) : tangentRelative p π f f :=
  ⟨fun _ => f,rfl,rfl,MarkedTrack.constant h hf⟩

theorem tangentRelative.symm {π : young p.get} {f g : Ambient}
    (h : tangentRelative p π f g) : tangentRelative p π g f := by
  obtain ⟨F,rfl,rfl,k⟩ := h
  exact ⟨F ∘ unitInterval.symm,by simp,by simp,k.reverse⟩

theorem tangentRelative.mul {π τ : young p.get} {f g a b : Ambient}
    (h : tangentRelative p π f g) (k : tangentRelative p τ a b) :
    tangentRelative p (π*τ) (f*a) (g*b) := by
  obtain ⟨F,rfl,rfl,hF⟩ := h
  obtain ⟨G,rfl,rfl,hG⟩ := k
  exact ⟨_,rfl,rfl,hF.mul hG⟩

theorem tangentRelative.first {π : young p.get} {f g : Ambient}
    (h : tangentRelative p π f g) : Marked p π f := by
  obtain ⟨F,rfl,rfl,hF⟩ := h
  exact hF.at_time 0

def fixedVectors : Subgroup (tangentHomeos p) where
  carrier := {f | tangentRelative p 1 f.val 1}
  one_mem' := tangentRelative.refl p (Marked.id p) Smooth.Diffeo.refl
  mul_mem' := by
    intro f g hf hg
    have a : tangentRelative p 1 f.val 1 := hf
    have b : tangentRelative p 1 g.val 1 := hg
    change tangentRelative p 1 (f.val*g.val) 1
    simpa only [one_mul] using a.mul p b
  inv_mem' := by
    intro f hf
    have a : tangentRelative p 1 f.val 1 := hf
    have b := tangentRelative.refl p ((a.first p).inv f.property.1) f.property.1.inv
    have e := b.mul p (a.symm p)
    rw [inv_one,one_mul,mul_one,inv_mul_cancel] at e
    exact e

instance fixedVectors_normal : (fixedVectors p).Normal where
  conj_mem f hf g := by
    obtain ⟨hg,π,m⟩ := g.property
    have k := (Smooth.framing_iff p hg).mp m
    have a : tangentRelative p 1 f.val 1 := hf
    have b := tangentRelative.refl p k hg
    have c := tangentRelative.refl p (k.inv hg) hg.inv
    have e := (b.mul p a).mul p c
    rw [mul_one,mul_one,mul_inv_cancel,mul_inv_cancel] at e
    exact e

abbrev TangentClasses := tangentHomeos p ⧸ fixedVectors p

def tangentClassOf : tangentHomeos p →* TangentClasses p := QuotientGroup.mk' _

theorem tangent_quotient (f g : tangentHomeos p) :
    tangentClassOf p f = tangentClassOf p g ↔
      ∃ π : young p.get, tangentRelative p π f.val g.val := by
  rw [tangentClassOf,QuotientGroup.mk'_apply,QuotientGroup.mk'_apply,QuotientGroup.eq]
  constructor
  · intro h
    obtain ⟨hf,π,k⟩ := f.property
    have hπ := (Smooth.framing_iff p hf).mp k
    have a : tangentRelative p 1 (f.val⁻¹ * g.val) 1 := h
    have e := (tangentRelative.refl p hπ hf).mul p (a.symm p)
    rw [mul_one,mul_one,mul_inv_cancel_left] at e
    exact ⟨π,e⟩
  rintro ⟨π,h⟩
  have a := tangentRelative.refl p ((h.first p).inv f.property.1) f.property.1.inv
  have e := a.mul p (h.symm p)
  rw [inv_mul_cancel,inv_mul_cancel] at e
  exact e

theorem tangent_quotient_one (f : tangentHomeos p) :
    tangentClassOf p f = 1 ↔ tangentRelative p 1 f.val 1 :=
  QuotientGroup.eq_one_iff f

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
