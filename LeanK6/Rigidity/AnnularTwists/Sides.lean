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

public import LeanK6.Rigidity.AnnularTwists.Band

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

namespace Collar

variable (A : Collar)

def left : TwoSphere := A.point (1/2)
def right : TwoSphere := A.point 4

theorem left_mem : (1/2:ℂ) ∈ shell := by
  simp only [shell,mem_ofPred_eq,norm_div,norm_one,Complex.norm_ofNat]
  norm_num

theorem right_mem : (4:ℂ) ∈ shell := by
  simp only [shell,mem_ofPred_eq,Complex.norm_ofNat]
  norm_num

theorem separated : A.left ≠ A.right :=
  fun h => (by norm_num : (1/2:ℂ) ≠ 4) (A.inj left_mem right_mem h)

theorem clear {z : ℂ} (hz : z ∈ shell) (hn : z ∉ band) : A.point z ∈ A.free := by
  rintro ⟨w,hw,h⟩
  exact hn ((A.inj (band_shell hw) hz h) ▸ hw)

theorem same_edge {a b : ℂ} (ha : a ∈ shell) (hn : a ∉ band) (e : ‖b‖ = ‖a‖) :
    A.point b ∈ connectedComponentIn A.free (A.point a) := by
  let S := Metric.sphere (0 : ℂ) ‖a‖
  have eq (z : ℂ) (hz : z ∈ S) : ‖z‖ = ‖a‖ := mem_sphere_zero_iff_norm.mp hz
  have h (z : ℂ) (hz : z ∈ S) : z ∈ shell := by
    simpa only [shell,mem_ofPred_eq,eq z hz] using! ha
  have hr : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  apply ((isPreconnected_sphere hr 0 ‖a‖).image _ (A.cont.mono (fun z => h z))).subset_connectedComponentIn
    (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr rfl)) _
  · exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr e)
  rintro _ ⟨z,hz,rfl⟩
  exact A.clear (h z hz) (by simpa only [band,mem_ofPred_eq,eq z hz] using! hn)

theorem left_free : A.left ∈ A.free := A.clear left_mem (by
  simp only [band,mem_ofPred_eq,norm_div,norm_one,Complex.norm_ofNat]
  norm_num)

theorem right_free : A.right ∈ A.free := A.clear right_mem (by
  simp only [band,mem_ofPred_eq,Complex.norm_ofNat]
  norm_num)

theorem two_sides {p : TwoSphere} (hp : p ∉ A.point '' shell) :
    A.left ∈ connectedComponentIn A.free p ∨ A.right ∈ connectedComponentIn A.free p := by
  obtain ⟨q,hq,⟨a,ha,rfl⟩,hn⟩ := reaches_edge A.large
    ⟨_,mem_image_of_mem A.point left_mem⟩ A.open_free A.cover hp
  have out : a ∉ middle := fun h => hn (interior_maximal (image_mono middle_shell)
    A.opened (mem_image_of_mem _ h))
  rw [connectedComponentIn_eq hq]
  have k : a ∉ band := fun h => out (band_middle h)
  by_cases h : ‖a‖ < 4
  · left
    apply A.same_edge ha k
    rw [norm_div,norm_one,Complex.norm_ofNat]
    exact le_antisymm ha.2 (le_of_not_gt (fun g => out ⟨h,g⟩))
  right
  apply A.same_edge ha k
  rw [Complex.norm_ofNat]
  exact le_antisymm (le_of_not_gt h) ha.1

end Collar

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
