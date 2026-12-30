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

public import LeanK6.Rigidity.AnnularTwists.SmoothMarkSpin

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

theorem standard (i j : Fin p.length) (t : I) :
    tangent (rotateMark p i t) j / Complex.I = speed expAtI i j t := by
  change (rotateFrame p i j t).val / Complex.I = _
  rw [rotateFrame,speed]
  split <;> rfl

theorem simple (i j : Fin p.length) (t : I) (z : ℂ) :
    germ (Start p) (rotateMark p i t) j z =
      location p j + speed expAtI i j t * (z-location p j) := by
  rw [←standard]; rfl

theorem on_track {i : Fin p.length} {F : I → Ambient} (h : Track (Start p) (rotateMark p i) F)
    (t : I) (j : Fin p.length) :
    Smooth.Pushes (location p j) (location p j) Complex.I
      (if j = i then (expAtI t).val else Complex.I) (F t) := by
  let u (z : ℂ) := speed expAtI i j t * z
  have a : Coordinates (location p j) (location p j) (F t) u := by
    refine ⟨by simp [u],?_⟩
    have e : Tendsto (fun z : ℂ => location p j + z) (𝓝 0) (𝓝 (location p j)) := by
      have c : Continuous (fun z : ℂ => location p j + z) := continuous_const.add continuous_id
      simpa only [add_zero] using (c.continuousAt (x := (0:ℂ))).tendsto
    filter_upwards [e.eventually (h.at_time t j)] with z hz
    rw [simple,add_sub_cancel_left] at hz
    exact hz
  let B := ContinuousLinearMap.mul ℝ ℂ (speed expAtI i j t)
  exact ⟨u,a,B,B.hasFDerivAt,div_mul_cancel₀ _ Complex.I_ne_zero⟩

theorem realize (i : Fin p.length) :
    ∃ (f : framedHomeos p) (F : I → Ambient), Pushed f.val (rotateMark p i) ∧
      SmoothRotation p i F expAtI ∧ F 1 = f.val := by
  obtain ⟨r,hr,e⟩ := Local.separation (ContinuousMap.const Unit (Start p))
  let x := location p i
  have a := Spin.family_around x hr
  let F := a.family.sphere
  have h₀ : F 0 = 1 := a.zero (Spin.zeroth _ hr)
  have k : Track (Start p) (rotateMark p i) F := by
    refine ⟨a.family.continuous_sphere,fun j t => ?_⟩
    filter_upwards [continuousAt_snd.tendsto
      (closedBall_mem_nhds (center (Start p) j) hr)] with q hq
    change q.2 ∈ closedBall (location p j) r at hq
    rw [mem_closedBall,dist_eq_norm] at hq
    rw [simple]
    apply congrArg OnePoint.some
    change Spin.around x r (q.1:ℝ) q.2 = _
    by_cases b : j = i
    · subst j
      rw [speed_on]
      exact Spin.core _ hr _ _ hq
    have d : 3*r ≤ ‖location p j - x‖ := e () j i b
    have y := norm_add_le (location p j - q.2) (q.2 - x)
    rw [sub_add_sub_cancel,norm_sub_rev (location p j) q.2] at y
    rw [Spin.away x hr _ _ (by linarith),speed_off b,one_mul,add_sub_cancel]
  have u : Pushed (F 1) (rotateMark p i) := ⟨F,h₀,rfl,k⟩
  exact ⟨⟨_,a.diffeo 1,1,u.finish⟩,F,u,
    ⟨Path.Homotopic.refl _,a.sphere,a.diffeo,h₀,on_track p k⟩,rfl⟩

end SmoothRotation

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
