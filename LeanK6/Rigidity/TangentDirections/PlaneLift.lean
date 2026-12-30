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

public import LeanK6.Rigidity.TangentDirections.PlaneSphere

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

structure Lift {m : ℕ} (x : Ordered m) (A : I → Ambient) : Prop where
  joint : Joint A
  diffeo : ∀ t, Diffeo (A t)
  zero : A 0 = 1
  far : ∀ t, ∀ᶠ z in 𝓝 (OnePoint.infty : TwoSphere), A t z = z
  pushes : ∀ t i, Pushes (center x i) (center x i) (tangent x i) (tangent x i) (A t)

theorem lift_inverse {m : ℕ} {x : Ordered m} (H : PlaneFamily I)
    (d : Diffeo (H.sphere 1)) (h₀ : H.sphere 0 = 1)
    (a : ∀ i, ∃ W, Arc H.move (center x i) (tangent x i) W) :
    ∃ A, Lift x A ∧ A 1 = (H.sphere 1)⁻¹ := by
  obtain ⟨R,hr,e⟩ := H.support
  have k : Disk (H.plane 1).symm R := ⟨hr,inverse_regular _ _ d,fun z hz =>
    (H.plane 1).symm_apply_eq.mpr (e _ _ hz.le).symm⟩
  have l (z : ℂ) : H.move 0 z = z := by
    apply OnePoint.coe_injective
    rw [←H.sphere_finite,h₀]; rfl
  obtain ⟨F,hF,u,u₀,u₁⟩ := k.relative H l ((H.plane 1).symm_apply_apply) a
  refine ⟨hF.family.sphere,⟨hF.sphere,hF.diffeo,hF.zero u₀,hF.far,
    fun t => hF.push (u t)⟩,?_⟩
  apply Homeomorph.ext
  intro z
  apply (H.sphere 1).eq_symm_apply.mpr
  cases z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change ((H.plane 1 (F 1 z) : ℂ):TwoSphere) = z
    rw [u₁,Homeomorph.apply_symm_apply]

theorem marked_lift {α : Type*} {p : List α} (H : PlaneFamily I)
    (d : Diffeo (H.sphere 1)) (h₀ : H.sphere 0 = 1)
    (a : MarkedTrack p 1 H.sphere) :
    ∃ A, Lift (Special.affineSource p) A ∧ A 1 = (H.sphere 1)⁻¹ := by
  apply lift_inverse H d h₀
  intro i
  obtain ⟨u,h,k⟩ := a.vectors i
  apply arc_of_family h Complex.I_ne_zero (fun t => (h.positive t).1)
  intro t
  exact (k t).mono fun q hq => OnePoint.coe_injective hq

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
