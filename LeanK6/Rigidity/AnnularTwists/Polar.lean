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

public import LeanK6.Rigidity.AnnularTwists.Primitive
public import LeanK6.Rigidity.AnnularTwists.SecantIndex
public import LeanK6.Rigidity.AnnularTwists.Dehn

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

variable {A : Collar} {T : Ambient} {q : ℂ → ℂ}

theorem right_ne {z : ℂ} (hz : z ∈ middle) : z ≠ 4 := by
  rintro rfl
  exact (ne_of_lt hz.1) (Complex.norm_ofNat _)

theorem coordinates (hR : T A.right = ∞) : ∃ q, Primitive.Coordinates A T q := by
  have ok (z : ℂ) (hz : z ∈ middle) : ∃ w : ℂ, (w : TwoSphere) = T (A.point z) := by
    apply OnePoint.ne_infty_iff_exists.mp
    intro e
    exact right_ne hz (A.inj (Collar.middle_shell hz) Collar.right_mem
      (T.injective (e.trans hR.symm)))
  exact ⟨fun z => if h : z ∈ middle then (ok z h).choose else 0,
    fun z hz => by simp only [dite_eq_left hz]; exact (ok z hz).choose_spec⟩

theorem ofReal {r : ℝ} (hr : r ∈ Ioo (1/2:ℝ) 4) : (r : ℂ) ∈ middle := by
  have hp : 0 ≤ r := le_trans (by norm_num) hr.1.le
  simpa only [middle,mem_ofPred_eq,Complex.norm_real,Real.norm_of_nonneg hp] using And.intro hr.2 hr.1

theorem interval {r : ℝ} (hr : r ∈ Icc (1:ℝ) 2) : (r : ℂ) ∈ band := by
  have hp : 0 ≤ r := le_trans (by norm_num) hr.1
  simpa only [band,mem_ofPred_eq,Complex.norm_real,Real.norm_of_nonneg hp] using And.intro hr.2 hr.1

theorem blend_closed {a b r s : ℝ} (t : I) (u : r ∈ Icc a b) (v : s ∈ Icc a b) :
    blend t r s ∈ Icc a b :=
  ⟨(blend_same t a).symm.trans_le (blend_mono t u.1 v.1),
    (blend_mono t u.2 v.2).trans_eq (blend_same t b)⟩

end Polar

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
