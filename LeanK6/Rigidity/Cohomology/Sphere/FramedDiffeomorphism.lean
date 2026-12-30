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

public import LeanK6.Rigidity.Cohomology.Sphere.SmoothChart
public import LeanK6.Rigidity.Cohomology.Sphere.SmoothRepresentative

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
open scoped Classical unitInterval

namespace FramedMotion


open Topology Filter

theorem DiskIsotopy.diffeo {m : ℕ} {x y : Ordered m} (A : DiskIsotopy x y) (t : I) :
    Smooth.Diffeo (A.sphere t) := by
  obtain ⟨R,_,hR⟩ := A.family.support
  have hi : ∀ᶠ z : TwoSphere in 𝓝 OnePoint.infty, A.sphere t z = z := by
    filter_upwards [(exterior_open R).mem_nhds (exterior_infty R)] with z hz
    exact A.family.map_fixed hR t _ hz
  refine ⟨Smooth.sphere_of_plane (A.regular t).smooth (fun _ => rfl) hi,
    Smooth.sphere_of_plane (PlaneRegular.inverse (A.family.plane t) (A.regular t)) ?_ ?_⟩
  · intro z
    apply (A.sphere t).symm_apply_eq.mpr
    exact congrArg OnePoint.some ((A.family.plane t).apply_symm_apply z).symm
  filter_upwards [hi] with z hz
  exact (A.sphere t).symm_apply_eq.mpr hz.symm

theorem AffineAt.push_of_diffeo {m : ℕ} {x y : Ordered m} {f : Ambient} (h : AffineAt x y f)
    (hm : 0 < m) (hf : Smooth.Diffeo f) : ∃ a : Path x y, Pushed f a := by
  cases m with
  | zero => omega
  | succ m =>
    have h₁ : Smooth.Diffeo (Punctured.conjugate x y f) :=
      ((Smooth.chart_diffeo y).comp hf).comp (Smooth.chart_diffeo x).inv
    have h₂ : Smooth.Diffeo (Punctured.conjugate y x f⁻¹) :=
      ((Smooth.chart_diffeo x).comp hf.inv).comp (Smooth.chart_diffeo y).inv
    exact h.push_of_smooth
      ((h₁.forward.plane (Punctured.conjugate_infty h)).of_le (by simp))
      ((h₂.forward.plane (Punctured.conjugate_infty h.inverse)).of_le (by simp))


end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
