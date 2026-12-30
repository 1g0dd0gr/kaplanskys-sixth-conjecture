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

public import LeanK6.Rigidity.TangentDirections.Straighten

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

theorem toTangent_injective : Function.Injective (toTangent p) := by
  apply (injective_iff_map_eq_one _).mpr
  intro z hz
  obtain ⟨f,rfl⟩ := QuotientGroup.mk'_surjective (fixedHomeos p) z
  have h := (tangent_quotient_one p (fromAffine p f)).mp hz
  obtain ⟨π,a⟩ := f.property.2
  have e : π = 1 := (affine_marks a).unique (h.first p)
  subst π
  exact (QuotientGroup.eq_one_iff f).mpr
    (relative_of_tangent h a (AffineAt.refl _))

theorem tangent_normal_form (f : tangentHomeos p) :
    ∃ g : framedHomeos p, tangentClassOf p (fromAffine p g) = tangentClassOf p f := by
  obtain ⟨g,π,H,h₀,h₁,hH,_⟩ := tangent_representative f
  exact ⟨g,(tangent_quotient p _ _).mpr ⟨π,H,h₀,h₁,hH⟩⟩

theorem toTangent_surjective : Function.Surjective (toTangent p) := by
  intro z
  obtain ⟨f,rfl⟩ := QuotientGroup.mk'_surjective (fixedVectors p) z
  obtain ⟨g,hg⟩ := tangent_normal_form p f
  exact ⟨classOf p g,hg⟩

def tangentIdentify : SphereClasses p ≃* TangentClasses p :=
  MulEquiv.ofBijective (toTangent p) ⟨toTangent_injective p,toTangent_surjective p⟩

theorem tangentIdentify_classOf (f : framedHomeos p) :
    tangentIdentify p (classOf p f) = tangentClassOf p (fromAffine p f) := toTangent_classOf p f

theorem tangentIdentify_symm_classOf (f : framedHomeos p) :
    (tangentIdentify p).symm (tangentClassOf p (fromAffine p f)) = classOf p f :=
  (tangentIdentify p).symm_apply_apply (classOf p f)

theorem tangentIdentify_push (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    {π : young p.get} (A : Representative p π) :
    tangentIdentify p (identify p h y (framedSpherePush p h y (diskElement p A))) =
      tangentClassOf p (fromAffine p (endpoint p A)) := by
  rw [identify_push,tangentIdentify_classOf]

theorem tangent_disk_representative (h : 3 ≤ p.length) (z : TangentClasses p) :
    ∃ (π : young p.get) (A : Representative p π),
      tangentClassOf p (fromAffine p (endpoint p A)) = z := by
  obtain ⟨g,rfl⟩ := (tangentIdentify p).surjective z
  obtain ⟨π,A,rfl⟩ := geometric_representative p h g
  exact ⟨π,A,(tangentIdentify_classOf p _).symm⟩

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
