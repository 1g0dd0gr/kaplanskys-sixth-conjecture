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

public import LeanK6.Rigidity.AnnularTwists.PrimitiveAbout
public import LeanK6.Rigidity.AnnularTwists.PrimitiveDoor
public import LeanK6.Rigidity.AnnularTwists.PrimitiveChart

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

namespace Primitive.Coordinates

variable {A : Collar} {T : Ambient} {q : ℂ → ℂ} (eq : Coordinates A T q)

include eq

theorem radial {u v : ℝ} (hu : 1/2 ≤ u) (hv : v ≤ 4) (huv : u ≤ v)
    (hm : ∀ r ∈ Icc u v, r ≠ 3/2) :
    Index.about (fun t => q (orbit t)) (T (A.point u)) =
      Index.about (fun t => q (orbit t)) (T (A.point v)) := by
  let J (r : ℝ) := T (A.point r)
  have mem (r : ℝ) (hr : r ∈ Icc u v) : (r : ℂ) ∈ shell := by
    have h := hu.trans hr.1
    rw [shell,mem_ofPred_eq,Complex.norm_real,Real.norm_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans h)]
    exact ⟨hr.2.trans hv,h⟩
  have cj : ContinuousOn J (Icc u v) := T.continuous.comp_continuousOn
    (A.cont.comp Complex.continuous_ofReal.continuousOn (fun r hr => mem r hr))
  have h : ContinuousOn (Index.about (fun t => q (orbit t))) (J '' Icc u v) := by
    rintro _ ⟨r,hr,rfl⟩
    apply ContinuousAt.continuousWithinAt
    apply Index.about_continuousAt (eq.continuous.comp_continuous orbit_cont orbit_mem)
      (congrArg q orbit_loop)
    intro t ht
    rw [Function.comp_apply,eq _ (orbit_mem t)] at ht
    have b := A.inj (Collar.middle_shell (orbit_mem t)) (mem r hr) (T.injective ht)
    apply hm r hr
    have k := congrArg (fun z : ℂ => ‖z‖) b
    rw [orbit_norm,Complex.norm_real,Real.norm_of_nonneg
      ((by norm_num : (0:ℝ) ≤ 1/2).trans (hu.trans hr.1))] at k
    exact k.symm
  exact isPreconnected_Icc.constant (h.comp cj (mapsTo_image _ _))
    (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv)

theorem left (hL : T A.left = ((0:ℂ):TwoSphere)) :
    Index.ind (fun t => q (orbit t) - q 1) = Index.ind (fun t => q (orbit t)) := by
  have h₁ : (1:ℂ) ∈ middle := by norm_num [middle]
  have e := eq.radial (u:=1/2) (v:=1) le_rfl (by norm_num) (by norm_num)
    (fun r hr => (hr.2.trans_lt (by norm_num : (1:ℝ) < 3/2)).ne)
  rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,← eq _ h₁] at e
  unfold Collar.left at hL
  rw [hL] at e
  simpa only [Index.about,OnePoint.elim_some,sub_zero] using! e.symm

theorem right (hR : T A.right = ∞) :
    Index.ind (fun t => q (orbit t) - q 2) = 0 := by
  have h₂ : (2:ℂ) ∈ middle := by norm_num [middle]
  have e := eq.radial (u:=2) (v:=4) (by norm_num) le_rfl (by norm_num)
    (fun r hr => ((by norm_num : (3:ℝ)/2 < 2).trans_le hr.1).ne')
  unfold Collar.right at hR
  rw [Complex.ofReal_ofNat,Complex.ofReal_ofNat,← eq _ h₂,hR] at e
  exact e

end Primitive.Coordinates

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
