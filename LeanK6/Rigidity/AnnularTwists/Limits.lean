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

public import LeanK6.Rigidity.AnnularTwists.Polar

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
open CompactDiffeo

namespace Polar

variable {A : Collar} {T F : Ambient} {q G : ℂ → ℂ} {a b Q : ℝ} {U : Set TwoSphere}

theorem axis_cont (A : Collar) (T : Ambient) :
    ContinuousOn (fun s : ℝ => T (A.point s)) (Icc (1/2:ℝ) 4) := by
  apply T.continuous.comp_continuousOn
  refine A.cont.comp Complex.continuous_ofReal.continuousOn ?_
  intro r hr
  have hp : 0 ≤ r := le_trans (by norm_num) hr.1
  simpa only [shell,mem_ofPred_eq,Complex.norm_real,Real.norm_of_nonneg hp] using And.intro hr.2 hr.1

theorem axis_near (c : Primitive.Coordinates A T q) (hL : T A.left = ((0:ℂ):TwoSphere)) (ha : 0 < a) :
    ∃ s ∈ Ioo (1/2:ℝ) 1, ‖q s‖ < a := by
  have h := axis_cont A T (1/2) (by norm_num : (1/2:ℝ) ∈ Icc (1/2:ℝ) 4)
  have k : Tendsto (fun s : ℝ => T (A.point s)) (𝓝[>] (1/2:ℝ)) (𝓝 (T A.left)) := by
    rw [Collar.left,show (1/2:ℂ) = ↑(1/2:ℝ) by norm_num]
    exact h.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (Icc_mem_nhdsGT (by norm_num))))
  rw [hL] at k
  obtain ⟨s,hs,hq⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (1/2:ℝ) < 1))).and
    (k.eventually (eventually_mem_set.mpr
      ((OnePoint.isOpenMap_coe _ (isOpen_ball (x:=(0:ℂ)) (ε:=a))).mem_nhds
        (mem_image_of_mem _ (mem_ball_self ha)))))).exists
  refine ⟨s,hs,?_⟩
  rw [← c s (ofReal ⟨hs.1,hs.2.trans (by norm_num)⟩)] at hq
  obtain ⟨z,hz,e⟩ := hq
  exact OnePoint.coe_injective e ▸ (mem_ball_zero_iff.mp hz)

theorem axis_far (c : Primitive.Coordinates A T q) (hR : T A.right = ∞) (b : ℝ) :
    ∃ s ∈ Ioo (2:ℝ) 4, b < ‖q s‖ := by
  have h := axis_cont A T 4 (by norm_num : (4:ℝ) ∈ Icc (1/2:ℝ) 4)
  have k : Tendsto (fun s : ℝ => T (A.point s)) (𝓝[<] (4:ℝ)) (𝓝 (T A.right)) := by
    rw [Collar.right,show (4:ℂ) = ↑(4:ℝ) by norm_num]
    exact h.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (Icc_mem_nhdsLT (by norm_num))))
  rw [hR] at k
  obtain ⟨s,hs,hq⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (by norm_num : (2:ℝ) < 4))).and
    (k.eventually (eventually_mem_set.mpr
      ((exterior_open b).mem_nhds (exterior_infty _))))).exists
  refine ⟨s,hs,?_⟩
  rw [← c s (ofReal ⟨lt_trans (by norm_num) hs.1,hs.2⟩)] at hq
  exact (exterior_finite _ _).mp hq

end Polar

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
