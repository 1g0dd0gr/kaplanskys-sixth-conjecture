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

public import LeanK6.Rigidity.TangentDirections.PlaneReturn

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

theorem Disk.relative {m : ℕ} {x : Ordered m} {f : ℂ ≃ₜ ℂ} {R : ℝ} (d : Disk f R)
    (H : PlaneFamily I) (h₀ : ∀ z, H.move 0 z = z) (h₁ : ∀ z, f (H.move 1 z) = z)
    (ha : ∀ i, ∃ W, Arc H.move (center x i) (tangent x i) W) : Connect x id f := by
  obtain ⟨J,r,start,finish⟩ := d.smooth_isotopy
  choose W e using ha
  let L := r.family.comp H
  let V i := average r.family.move (center x i) (W i)
  have k (i : Fin m) : Secants L.move (center x i) (tangent x i) (V i) := by
    refine ⟨(e i).average_continuous r.spatial,fun t => ?_,(e i).average_sec r.spatial⟩
    unfold V
    rw [(e i).average_zero]
    exact fun hz => tangent_ne x i ((r.regular _).nonsingular _ (hz.trans (map_zero _).symm))
  obtain ⟨w,hw⟩ := Slide.far k
  obtain ⟨A,a,b,fix⟩ := carry (Slide.loop w k)
  have points (t : I) : Frames x (Slide.loop w k (t,0)) (r.family.move t) := by
    refine ⟨fun i => ?_,fun i => ?_⟩
    · rw [Slide.initial_points]
      change _ = r.family.move t (H.move t _)
      rw [(e i).point]
    rw [Slide.initial_vectors]
    exact ((e i).average_zero _).symm
  have loop (t : I) : Frames x x ((A t) ∘ (r.family.move t)) := by
    have u := b t
    rw [hw t] at u
    exact u.comp (points t) (a.spatial.diff t) (r.spatial.diff t)
  have hA (t : I) (hl : L.move t = id) : A t = id :=
    fix t (fun s => (Slide.static_loop w k t hl s).trans (Slide.static_loop w k t hl 0).symm)
  have e₀ : A 0 = id := hA _ (funext fun z => by
    change J 0 (H.move 0 z) = z
    rw [start,h₀])
  have e₁ : A 1 = id := hA _ (funext fun z => by
    change J 1 (H.move 1 z) = z
    rw [finish,h₁])
  have h := (a.comp r.run).smooth_connect loop
  have h0 : r.family.move 0 = id := funext start
  have h1 : r.family.move 1 = f := funext finish
  rwa [e₀,e₁,h0,h1,Function.id_comp,Function.id_comp] at h

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
