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

public import LeanK6.Rigidity.AnnularTwists.SmoothMarkExchange
public import LeanK6.Rigidity.AnnularTwists.SmoothMarkDerivative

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

open Tangent

variable {α : Type*} (p : List α)

namespace SmoothRotation

variable {p} {i : Fin p.length} {F : I → Ambient} {a : Path one.upper one.upper}

theorem comparison {g : Ambient} (h : SmoothRotation p i F a) (k : Pushed g (rotateMark p i)) :
    tangentRelative p 1 (g⁻¹ * F 1) 1 := by
  obtain ⟨K,k₀,k₁,c,b⟩ := reframe k h.once
  let A t := (K t)⁻¹ * F t
  have m : MarkedTrack p 1 A := by
    refine ⟨(continuous_inverse K c).comp (continuous_fst.prodMk h.smooth.continuous),fun j => ?_⟩
    have l (t) : Smooth.Pushes (location p j) (location p j) Complex.I
        (speed a i j t * Complex.I) (F t) := by
      rw [speed,div_mul_cancel₀ _ Complex.I_ne_zero]
      exact h.vector _ _
    have d := divide_family (speed_continuous a i j) (speed_ne a i j) h.smooth h.positive l
    exact ⟨_,d,cancel_models (speed_ne a i j) d (h.smooth.models (fun t => h.fixed t j)) (b j)⟩
  exact tangentRelative.symm p ⟨A,by simp [A,k₀,h.start],by simp [A,k₁],m⟩

theorem class_eq (hn : 0 < p.length) {g : framedHomeos p} {f : tangentHomeos p}
    (k : Pushed g.val (rotateMark p i)) (h : SmoothRotation p i F a) (e : F 1 = f.val) :
    smoothIdentify p hn (classOf p g) = smoothClassOf p f := by
  have d := h.comparison k
  rw [e] at d
  rw [smoothIdentify_classOf,smooth_quotient]
  have k' := (smooth_relative_iff p hn (g.property.1.inv.comp f.property.1)
    Smooth.Diffeo.refl).mpr d
  have u := (smoothRelative.refl p (affine_marks (π := 1) k.finish) g.property.1).mul p
    (k'.symm p)
  rw [mul_one,mul_one,mul_inv_cancel_left] at u
  exact ⟨1,u⟩

end SmoothRotation

theorem marks_image (hn : 0 < p.length) :
    smoothIdentify p hn '' markingClasses p = smoothMarks p := by
  ext z
  constructor
  · rintro ⟨_,⟨g,i,k,rfl⟩,rfl⟩
    obtain ⟨f,F,_,h,e⟩ := SmoothRotation.realize p i
    exact ⟨fromAffine p f,i,F,expAtI,h,e,(SmoothRotation.class_eq hn (g := g)
      (f := fromAffine p f) k h e).symm⟩
  rintro ⟨f,i,F,a,h,e,rfl⟩
  obtain ⟨g,_,k,_,_⟩ := SmoothRotation.realize p i
  exact ⟨classOf p g,⟨g,i,k,rfl⟩,SmoothRotation.class_eq hn (g := g) k h e⟩

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
