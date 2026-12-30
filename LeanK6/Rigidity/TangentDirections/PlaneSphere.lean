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

public import LeanK6.Rigidity.TangentDirections.SphereVector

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

namespace PlaneFlow

open Tangent Smooth

namespace SmoothPlane

variable {F : ℝ → ℂ → ℂ} (h : SmoothPlane F)

theorem sphere : Joint h.family.sphere := by
  intro t p
  cases p using OnePoint.rec with
  | infty =>
    obtain ⟨R,_,e⟩ := h.family.support
    have k : Tendsto (fun q : I × ℂ => coordinate OnePoint.infty q.2) (𝓝 (t,0))
        (𝓝 OnePoint.infty) := by
      simpa only [Function.comp_def,coordinate_zero] using
        (((coordinate OnePoint.infty).continuous.comp
          (OnePoint.continuous_coe.comp continuous_snd)).continuousAt (x := (t,0))).tendsto
    refine ⟨Prod.snd,contDiffAt_snd,?_⟩
    filter_upwards [k.eventually ((exterior_open R).eventually_mem (exterior_infty R))] with q hq
    exact h.family.map_fixed e q.1 _ hq
  | coe z =>
    let u (q : ℝ × ℂ) := F q.1 (z+q.2) - F t z
    have c : ContDiff ℝ ∞ u :=
      (h.smooth.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd))).sub contDiff_const
    refine ⟨u,c.contDiffAt,Eventually.of_forall fun q => ?_⟩
    change ((F q.1 (z+q.2) : ℂ):TwoSphere) = ((F t z + u ((q.1:ℝ),q.2) : ℂ):TwoSphere)
    simp [u]

theorem diffeo (t : I) : Diffeo (h.family.sphere t) :=
  sphere_diffeo h.family t (h.regular _)

theorem zero (e : F 0 = id) : h.family.sphere 0 = 1 := by
  apply Homeomorph.ext
  intro z
  cases z using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg OnePoint.some (congrFun e z)

theorem far (t : I) : ∀ᶠ z in 𝓝 (OnePoint.infty : TwoSphere), h.family.sphere t z = z := by
  obtain ⟨R,_,e⟩ := h.family.support
  filter_upwards [(exterior_open R).mem_nhds (exterior_infty R)] with z hz
  exact h.family.map_fixed e t _ hz

theorem push {m : ℕ} {x : Ordered m} {t : I} (e : Frames x x (F t)) (i : Fin m) :
    Pushes (center x i) (center x i) (tangent x i) (tangent x i) (h.family.sphere t) := by
  let z := center x i
  let u (w : ℂ) := F t (z+w) - z
  have a : Coordinates z z (h.family.sphere t) u := by
    refine ⟨by simp [u,z,e.points],Eventually.of_forall fun d => ?_⟩
    change ((F t (z+d):ℂ):TwoSphere) = ((z+u d:ℂ):TwoSphere)
    simp [u]
  have b := ((h.regular t).differentiable (z+0)).hasFDerivAt.comp (0:ℂ)
    ((hasFDerivAt_id (𝕜 := ℝ) (0:ℂ)).const_add z)
  refine ⟨u,a,_,b.sub_const z,?_⟩
  change fderiv ℝ (F t) (z+0) (tangent x i) = _
  rw [add_zero]
  exact e.vectors i

end SmoothPlane

theorem inverse_regular (H : PlaneFamily I) (t : I) (hd : Diffeo (H.sphere t)) :
    PlaneRegular (H.plane t).symm := by
  have hi : (H.sphere t)⁻¹ OnePoint.infty = OnePoint.infty := by
    exact (H.sphere t).symm_apply_eq.mpr (H.sphere_infty t).symm
  have c : ContDiff ℝ ∞ (H.plane t) := by
    have e : finitePart (H.sphere t) (H.sphere_infty t) = H.plane t := funext fun z =>
      OnePoint.coe_injective (finitePart_eq _ _ _)
    rw [←e]
    exact hd.forward.plane _
  have d : ContDiff ℝ ∞ (H.plane t).symm := by
    have e : finitePart (H.sphere t)⁻¹ hi = (H.plane t).symm := by
      funext z
      apply OnePoint.coe_injective
      rw [finitePart_eq]
      exact (H.sphere t).symm_apply_eq.mpr
        (congrArg OnePoint.some ((H.plane t).apply_symm_apply z).symm)
    rw [←e]
    exact hd.backward.plane _
  exact ⟨d,fun z => inj_of_inverse (d.differentiable (by simp) z)
    (c.differentiable (by simp) _) (Eventually.of_forall fun w =>
      (H.plane t).apply_symm_apply w)⟩

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
