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

public import LeanK6.Rigidity.TangentDirections.SmoothRelative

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

def fixedSmooth : Subgroup (tangentHomeos p) where
  carrier := {f | smoothRelative p 1 f.val 1}
  one_mem' := smoothRelative.refl p (Marked.id p) Smooth.Diffeo.refl
  mul_mem' := by
    intro f g hf hg
    have a : smoothRelative p 1 f.val 1 := hf
    have b : smoothRelative p 1 g.val 1 := hg
    change smoothRelative p 1 (f.val*g.val) 1
    simpa only [one_mul] using a.mul p b
  inv_mem' := by
    intro f hf
    have a : smoothRelative p 1 f.val 1 := hf
    change smoothRelative p 1 f.val⁻¹ 1
    simpa only [inv_one] using a.inv p

instance fixedSmooth_normal : (fixedSmooth p).Normal where
  conj_mem f hf g := by
    obtain ⟨hg,π,m⟩ := g.property
    have k := (Smooth.framing_iff p hg).mp m
    have a : smoothRelative p 1 f.val 1 := hf
    have b := smoothRelative.refl p k hg
    have e := (b.mul p a).mul p (b.inv p)
    rw [mul_one,mul_one,mul_inv_cancel,mul_inv_cancel] at e
    exact e

abbrev SmoothTangentClasses := tangentHomeos p ⧸ fixedSmooth p

def smoothClassOf : tangentHomeos p →* SmoothTangentClasses p := QuotientGroup.mk' _

theorem smooth_quotient (f g : tangentHomeos p) :
    smoothClassOf p f = smoothClassOf p g ↔
      ∃ π : young p.get, smoothRelative p π f.val g.val := by
  rw [smoothClassOf,QuotientGroup.mk'_apply,QuotientGroup.mk'_apply,QuotientGroup.eq]
  constructor
  · intro h
    obtain ⟨hf,π,k⟩ := f.property
    have hπ := (Smooth.framing_iff p hf).mp k
    have a : smoothRelative p 1 (f.val⁻¹ * g.val) 1 := h
    have e := (smoothRelative.refl p hπ hf).mul p (a.symm p)
    rw [mul_one,mul_one,mul_inv_cancel_left] at e
    exact ⟨π,e⟩
  rintro ⟨π,h⟩
  have a := (smoothRelative.refl p ((h.tangent p).first p) f.property.1).inv p
  have e := a.mul p (h.symm p)
  rw [inv_mul_cancel,inv_mul_cancel] at e
  exact e

theorem smooth_quotient_one (f : tangentHomeos p) :
    smoothClassOf p f = 1 ↔ smoothRelative p 1 f.val 1 := QuotientGroup.eq_one_iff f

theorem fixed_eq (hn : 0 < p.length) : fixedVectors p = fixedSmooth p :=
  Subgroup.ext fun f => (smooth_relative_iff p hn f.property.1 Smooth.Diffeo.refl).symm

def smoothComparison (hn : 0 < p.length) : TangentClasses p ≃* SmoothTangentClasses p :=
  QuotientGroup.quotientMulEquivOfEq (fixed_eq p hn)

theorem smoothComparison_classOf (hn : 0 < p.length) (f : tangentHomeos p) :
    smoothComparison p hn (tangentClassOf p f) = smoothClassOf p f :=
  QuotientGroup.quotientMulEquivOfEq_mk (fixed_eq p hn) f

def smoothIdentify (hn : 0 < p.length) : SphereClasses p ≃* SmoothTangentClasses p :=
  (tangentIdentify p).trans (smoothComparison p hn)

theorem smoothIdentify_classOf (hn : 0 < p.length) (f : framedHomeos p) :
    smoothIdentify p hn (classOf p f) = smoothClassOf p (fromAffine p f) :=
  smoothComparison_classOf p hn _

theorem smoothIdentify_symm_classOf (hn : 0 < p.length) (f : framedHomeos p) :
    (smoothIdentify p hn).symm (smoothClassOf p (fromAffine p f)) = classOf p f := by
  rw [←smoothIdentify_classOf p hn,MulEquiv.symm_apply_apply]

theorem smooth_disk_representative (h : 3 ≤ p.length) (z : SmoothTangentClasses p) :
    ∃ (π : young p.get) (A : Representative p π),
      smoothClassOf p (fromAffine p (endpoint p A)) = z := by
  obtain ⟨g,rfl⟩ := (smoothComparison p (by omega)).surjective z
  obtain ⟨π,A,rfl⟩ := tangent_disk_representative p h g
  exact ⟨π,A,(smoothComparison_classOf p _ _).symm⟩

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
