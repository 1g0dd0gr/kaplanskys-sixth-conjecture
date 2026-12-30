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

public import LeanK6.Rigidity.AnnularTwists.FullCircle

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

namespace Spin

variable {m : ℕ}

structure Gap (S : Finset (Fin m)) (z : Cell (regions S 0 1)) : Prop where
  small : ∀ i ∈ S, ‖z.val.val i‖ < 1/2
  big : ∀ i ∉ S, 4 < ‖z.val.val i‖

theorem gap_exists (S : Finset (Fin m)) : ∃ z : Cell (regions S 0 1), Gap S z := by
  obtain ⟨r,hr⟩ := exists_scale S (by norm_num : 0 < (1:ℝ)/2)
    (by norm_num : 0 < (4:ℝ)) (by norm_num : 1 < (2:ℝ))
  let x := hr.conf (by norm_num)
  have e (i : Fin m) : ‖x.val i‖ = r i := hr.abs_val _ i
  have k (i : Fin m) : x.val i ∈ regions S 0 1 i := by
    by_cases hi : i ∈ S
    · rw [regions,ite_eq_left hi,mem_ball_zero_iff,e]
      exact (hr.inside i hi).trans (by norm_num)
    rw [regions,ite_eq_right hi,Rotate.exterior,mem_ofPred_eq,sub_zero,e]
    exact lt_trans (by norm_num) (hr.outside i hi)
  exact ⟨⟨x,k⟩,fun i hi => (e i).trans_lt (hr.inside i hi),
    fun i hi => (hr.outside i hi).trans_eq (e i).symm⟩

theorem ambient (S : Finset (Fin m)) :
    ∃ (B : Ambient) (z : Cell (regions S 0 1)), Smooth.Diffeo B ∧ Gap S z ∧
      ∀ i, B (center (startPoint m) i) = (z.val.val i : TwoSphere) := by
  obtain ⟨z,hz⟩ := gap_exists S
  obtain ⟨B,d,b,_⟩ := carry (origin m) z.val (startPoint m).2
  exact ⟨B,z,d,hz,b.mark⟩

end Spin

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
