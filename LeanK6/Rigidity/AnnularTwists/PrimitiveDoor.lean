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

public import LeanK6.Rigidity.AnnularTwists.PrimitiveMotion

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

open Latitude

namespace Primitive

def orbit (t : I) : ℂ := point 0 (1 - 2*t.val)

theorem orbit_mem (t : I) : orbit t ∈ middle := point_mem _ _

theorem orbit_norm (t : I) : ‖orbit t‖ = 3/2 := by
  rw [orbit,point_norm,radius,clip_zero,add_zero]

theorem orbit_cont : Continuous orbit :=
  continuous_point continuous_const (continuous_const.sub (continuous_const.mul continuous_subtypeVal))

theorem orbit_loop : orbit 0 = orbit 1 := by
  rw [orbit,orbit,show (0:I).val = 0 from rfl,show (1:I).val = 1 from rfl,
    mul_zero,sub_zero,mul_one,show (1:ℝ)-2 = -1 by norm_num,point,point,turn_edge]

variable {q : ℂ → ℂ} (hc : ContinuousOn q middle) (hi : InjOn q middle)

theorem door (r : ℝ) (hr : r ≠ 0) :
    Index.over ((Latitude.door r hr).map (family hc hi 0).continuous) =
      Index.ind (fun t => q (orbit t) - q (point r 0)) := by
  rw [Latitude.door,Path.map_trans,Path.map_trans,← Path.map_symm,
    Index.trans,Index.trans,Index.symm,← Index.ind_path,← Index.ind_path,← Index.ind_path]
  change Index.ind (fun t => movement q 0 ⟨r*t.val,1⟩) +
    Index.ind (fun t => movement q 0 ⟨r,1-2*t.val⟩) +
    -Index.ind (fun t => movement q 0 ⟨r*t.val,-1⟩) = _
  simp only [movement_zero]
  have same : point 0 1 = point 0 (-1) := by rw [point,point,turn_edge]
  change Index.ind (fun t => q (point 0 1) - q (point (r*t.val) 0)) +
    Index.ind (fun t => q (orbit t) - q (point r 0)) +
    -Index.ind (fun t => q (point 0 (-1)) - q (point (r*t.val) 0)) = _
  rw [same,add_right_comm,add_neg_cancel,zero_add]

theorem difference :
    Index.weight (family hc hi 0) =
      Index.ind (fun t => q (orbit t) - q 1) - Index.ind (fun t => q (orbit t) - q 2) := by
  have h₁ : point (-1) 0 = 1 := by
    rw [point_zero,radius,clip_of ⟨le_rfl,by norm_num⟩]
    norm_num
  have h₂ : point 1 0 = 2 := by
    rw [point_zero,radius,clip_of ⟨by norm_num,le_rfl⟩]
    norm_num
  rw [Index.weight,Block.ringPath,Path.map_trans,← Path.map_symm,
    Index.trans,Index.symm,door,door,h₁,h₂,sub_eq_add_neg]

end Primitive

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
