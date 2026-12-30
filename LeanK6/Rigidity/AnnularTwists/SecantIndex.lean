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

public import LeanK6.Rigidity.AnnularTwists.SecantZone
public import LeanK6.Rigidity.AnnularTwists.SecantGerms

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

open CompactDiffeo

variable {U : Set TwoSphere} {G : ℂ → ℂ} {m : ℕ} {x : Ordered m} {a b Q : ℝ}

theorem Fixed.trail_index (f : Fixed U G) (h : Zone U a b) (D : Distortion G Q)
    (hx : Sides x U) (c : Clear U x) (i : Fin m) :
    Index.ind (fun t => ((f.trail c t).2 i).val) =
      if i ∈ inner U x then Index.ind (fun t => shrink G t ((a/2:ℝ):ℂ)) else 0 := by
  obtain ⟨d,hd,H⟩ := f.trail_secants c
  have nd := Complex.ofReal_ne_zero.mpr hd.ne'
  have hn : center x i + d ≠ center x i := fun h => nd (add_left_cancel (h.trans (add_zero _).symm))
  have e : i ∈ inner U x ↔ ((0 : ℂ) : TwoSphere) ∈ connectedComponentIn U ↑(center x i) := by
    simp [inner]
  rw [(H i).2]
  split_ifs with hi
  · exact Secant.inner_value f h D c.openSet (c.mem i) hn (H i).1 (e.mp hi)
  exact Secant.outer_value f h c.openSet (c.mem i) hn (H i).1
    ((hx i).2.2.resolve_left (mt e.mpr hi))

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
