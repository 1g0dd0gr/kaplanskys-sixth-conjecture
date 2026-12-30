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

public import LeanK6.Rigidity.AnnularTwists.Powers

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

open LeanK6.PeriodMaps.Atlas
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open Rotate Latitude

namespace Collar
variable {A : Collar} {F : Ambient}

theorem Dehn.inverse (h : A.Dehn F) : A.Dehn F⁻¹ := by
  obtain ⟨s,χ,c,b,e,a⟩ := h
  refine ⟨fun z hz => F.symm_apply_eq.mpr (s z hz).symm,fun r => -χ r,c.neg,?_,
    neg_eq_zero.mpr e,fun z hz => ?_⟩
  · rcases b with u|u
    · exact Or.inr (congrArg Neg.neg u)
    exact Or.inl ((congrArg Neg.neg u).trans (neg_neg _))
  let w := (Circle.exp (-χ ‖z‖) : ℂ) * z
  have eq : ‖w‖ = ‖z‖ := by unfold w; rw [norm_mul,Circle.norm_coe,one_mul]
  have hw : w ∈ band := by simpa only [band,mem_ofPred_eq,eq] using! hz
  apply F.symm_apply_eq.mpr
  change A.point z = F (A.point w)
  rw [a w hw,eq]
  unfold w
  rw [←mul_assoc,←Circle.coe_mul,Circle.exp_neg,mul_inv_cancel,Circle.coe_one,one_mul]

def via (T : Ambient) (A : Collar) : Collar where
  point z := T (A.point z)
  inj := T.injective.injOn.comp A.inj (mapsTo_univ _ _)
  cont := T.continuous.comp_continuousOn A.cont
  opened := by rw [← image_image]; exact T.isOpenMap _ A.opened

theorem Dehn.conj (h : A.Dehn F) (T : Ambient) :
    (via T A).Dehn (T * F * T⁻¹) := by
  obtain ⟨s,χ,c,b,e,a⟩ := h
  refine ⟨?_,χ,c,b,e,fun z hz => ?_⟩
  · intro z hz
    have k : T.symm z ∈ A.free := by
      rintro ⟨w,hw,hw'⟩
      exact hz ⟨w,hw,T.toEquiv.eq_symm_apply.mp hw'⟩
    change T (F (T.symm z)) = z
    rw [s _ k,T.apply_symm_apply]
  change T (F (T.symm (T (A.point z)))) = T _
  rw [T.symm_apply_apply,a z hz]

theorem via_smooth (h : Tube.SmoothShell A) {T : Ambient} (d : Smooth.Diffeo T) :
    Tube.SmoothShell (via T A) := by
  obtain ⟨B,f,a,b,c⟩ := h
  refine ⟨B*T⁻¹,f,a.comp d.inv,b,fun z hz => ?_⟩
  change B (T.symm (T (A.point z))) = _
  rw [T.symm_apply_apply,c z hz]

end Collar

variable {α : Type*} (p : List α)

theorem dehn_inverse {t : SphereClasses p} (h : t ∈ dehnClasses p) :
    t⁻¹ ∈ dehnClasses p := by
  obtain ⟨f,A,sm,hx,hd,rfl⟩ := h
  exact ⟨f⁻¹,A,sm,hx,hd.inverse,map_inv _ _⟩

theorem dehn_conj (g : SphereClasses p) {t : SphereClasses p} (h : t ∈ dehnClasses p) :
    g * t * g⁻¹ ∈ dehnClasses p := by
  obtain ⟨f,A,sm,hx,hd,rfl⟩ := h
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (fixedHomeos p) g
  refine ⟨u*f*u⁻¹,Collar.via u.val A,Collar.via_smooth sm u.property.1,?_,
    hd.conj u.val,?_⟩
  · obtain ⟨π,hπ⟩ := (u⁻¹).property.2
    rintro i ⟨z,hz,e⟩
    exact hx (π.val i) ⟨z,hz,(u.val.toEquiv.eq_symm_apply.mpr e).trans (hπ.mark i)⟩
  rw [map_mul,map_mul,map_inv]
  rfl

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
