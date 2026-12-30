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

public import LeanK6.Rigidity.TangentDirections.AllMarks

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

variable {x y : ℂ} {f : Ambient} {u : ℂ → ℂ} {v : LocalFamily}
  {F : I → Ambient} {G : PlaneFamily I}

theorem Coordinates.const_models (h : Coordinates x y f u) :
    Models x y (fun _ => f) (fun _ => u) :=
  fun s => (continuousAt_snd (p := (s, (0:ℂ)))).tendsto.eventually h.near

theorem Models.correct (a : Models x y F v) (b : Models x x G.sphere v) (hv : ∀ s, v s 0 = 0) :
    Models x y (fun s => F s * (G.sphere s)⁻¹) (fun _ => id) := by
  intro s
  let d (q : I × ℂ) := (G.plane q.1).symm (x+q.2) - x
  let p (q : I × ℂ) := (q.1,d q)
  have he : G.plane s x = x := by
    have h := (b s).self_of_nhds
    change G.sphere s (x+0 : ℂ) = (↑(x+v s 0) : TwoSphere) at h
    rw [PlaneFamily.sphere_finite,hv,add_zero] at h
    exact OnePoint.coe_injective h
  have hc : Continuous p := continuous_fst.prodMk
    ((G.continuous_plane_symm.comp
      (continuous_fst.prodMk (continuous_const.add continuous_snd))).sub continuous_const)
  have hp : p (s,0) = (s,0) := by
    simp only [p,d,add_zero,(G.plane s).symm_apply_eq.mpr he.symm,sub_self]
  have ht : Tendsto p (𝓝 (s,0)) (𝓝 (s,0)) := by
    simpa only [hp] using (hc.continuousAt (x := (s,0))).tendsto
  filter_upwards [ht.eventually (a s),ht.eventually (b s)] with q ha hb
  have eq : G.sphere q.1 (x + d q : ℂ) = (↑(x+q.2) : TwoSphere) := by
    rw [PlaneFamily.sphere_finite]
    apply congrArg OnePoint.some
    unfold d
    rw [add_sub_cancel]
    exact (G.plane q.1).apply_symm_apply _
  change G.sphere q.1 (x+d q : ℂ) = (↑(x+v q.1 (d q)) : TwoSphere) at hb
  have k := add_left_cancel (OnePoint.coe_injective (hb.symm.trans eq))
  rw [Homeomorph.mul_apply,show (G.sphere q.1)⁻¹ (x+q.2 : ℂ) = (↑(x+d q) : TwoSphere)
    from (G.sphere q.1).symm_apply_eq.mpr eq.symm,id_eq]
  change F q.1 (x+d q : ℂ) = (↑(y+v q.1 (d q)) : TwoSphere) at ha
  rwa [k] at ha

theorem Coordinates.correct (a : Coordinates x y f u) (s : I)
    (b : Coordinates x x (G.sphere s) u) :
    Coordinates x y (f * (G.sphere s)⁻¹) id := by
  let C := G.pull (continuous_const (y := s) (X := I))
  have h : Models x x C.sphere (fun _ => u) := b.const_models
  exact (a.const_models.correct h (fun _ => a.origin)).slice Family.identity 0

theorem sphere_diffeo (G : PlaneFamily I) (s : I) (hg : PlaneRegular (G.move s)) :
    Smooth.Diffeo (G.sphere s) := by
  obtain ⟨R,_,hR⟩ := G.support
  have hi : ∀ᶠ z : TwoSphere in 𝓝 OnePoint.infty, G.sphere s z = z := by
    filter_upwards [(exterior_open R).mem_nhds (exterior_infty R)] with z hz
    exact G.map_fixed hR s _ hz
  refine ⟨Smooth.sphere_of_plane hg.smooth (fun _ => rfl) hi,
    Smooth.sphere_of_plane (PlaneRegular.inverse (G.plane s) hg) ?_ ?_⟩
  · intro z
    apply (G.sphere s).symm_apply_eq.mpr
    exact congrArg OnePoint.some ((G.plane s).apply_symm_apply z).symm
  filter_upwards [hi] with z hz
  exact (G.sphere s).symm_apply_eq.mpr hz.symm

end Tangent

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
