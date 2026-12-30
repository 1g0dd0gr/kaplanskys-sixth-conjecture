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

public import LeanK6.Rigidity.TangentDirections.Group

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

variable {α : Type*} {p : List α} {π : young p.get} {F : I → Ambient}

namespace Tangent

abbrev target (p : List α) (π : young p.get) :=
  relabel π.val (Special.affineSource p)

theorem germ_at (p : List α) (π : young p.get) (i : Fin p.length) (z : ℂ) :
    germ (Special.affineSource p) (target p π) i z =
      location p (π.val i) + (z - location p i) := by
  rw [germ]
  change location p (π.val i) + (Complex.I / Complex.I) * _ = _
  rw [div_self Complex.I_ne_zero,one_mul]

theorem offset_tends (x : ℂ) (s : I) :
    Tendsto (fun q : I × ℂ => (q.1,q.2-x)) (𝓝 (s,x)) (𝓝 (s,0)) := by
  have hc : Continuous (fun q : I × ℂ => (q.1,q.2-x)) :=
    continuous_fst.prodMk (continuous_snd.sub continuous_const)
  simpa only [sub_self] using (hc.continuousAt (x := (s,x))).tendsto

theorem center_tends (x : ℂ) (s : I) :
    Tendsto (fun q : I × ℂ => (q.1,x+q.2)) (𝓝 (s,0)) (𝓝 (s,x)) := by
  have hc : Continuous (fun q : I × ℂ => (q.1,x+q.2)) :=
    continuous_fst.prodMk (continuous_const.add continuous_snd)
  simpa only [add_zero] using (hc.continuousAt (x := (s,0))).tendsto

theorem track_iff :
    Track (Special.affineSource p) (fun _ => target p π) F ↔
      (Continuous fun q : I × TwoSphere => F q.1 q.2) ∧
      ∀ i, Models (location p i) (location p (π.val i)) F (fun _ => id) := by
  constructor
  · intro h
    refine ⟨h.continuous,fun i s => ?_⟩
    filter_upwards [(center_tends (location p i) s).eventually (h.near i s)] with q hq
    simpa only [germ_at,add_sub_cancel_left,id_eq] using hq
  rintro ⟨hc,h⟩
  refine ⟨hc,fun i s => ?_⟩
  filter_upwards [(offset_tends (location p i) s).eventually (h i s)] with q hq
  rw [germ_at]
  simpa only [add_sub_cancel,id_eq] using hq

theorem track_marks (h : Track (Special.affineSource p) (fun _ => target p π) F) :
    MarkedTrack p π F :=
  ⟨h.continuous,fun i => ⟨_,Family.identity,(track_iff.mp h).2 i⟩⟩

theorem affine_marks {f : Ambient} (h : AffineAt (Special.affineSource p) (target p π) f) :
    Marked p π f :=
  (track_marks (π := π) (Track.of_const h)).at_time 0

end Tangent

variable (p)

def fromAffine : framedHomeos p →* tangentHomeos p where
  toFun f := ⟨f.val,f.property.1,by
    obtain ⟨π,h⟩ := f.property.2
    exact ⟨π,(Smooth.framing_iff p f.property.1).mpr (affine_marks h)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem tangent_of_relative {f g : Ambient}
    (h : Relative (Special.affineSource p) (target p π) f g) :
    tangentRelative p π f g := by
  obtain ⟨F,rfl,rfl,k⟩ := h
  exact ⟨F,rfl,rfl,track_marks k⟩

theorem fromAffine_fixed {f : framedHomeos p} (h : f ∈ fixedHomeos p) :
    fromAffine p f ∈ fixedVectors p :=
  tangent_of_relative p (π := 1) h

def toTangent : SphereClasses p →* TangentClasses p :=
  QuotientGroup.lift _ ((tangentClassOf p).comp (fromAffine p))
    (fun _ h => (tangent_quotient_one p _).mpr (fromAffine_fixed p h))

theorem toTangent_classOf (f : framedHomeos p) :
    toTangent p (classOf p f) = tangentClassOf p (fromAffine p f) := rfl

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
