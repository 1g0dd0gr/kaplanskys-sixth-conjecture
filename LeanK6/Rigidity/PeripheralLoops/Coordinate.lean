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

public import LeanK6.Rigidity.DiskTransport.Turn
public import LeanK6.Rigidity.Boundary.Edge
public import LeanK6.Rigidity.Boundary.Inertia

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.BoundaryRigidity.Peripheral

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Orbifold
open scoped unitInterval Classical

open RootForms.Collar RealLift PowerSumCurve
variable {r : ℕ} [NeZero r]

def coordinate (x : Stable 3 r) : OnePoint ℂ :=
  OnePoint.map (fun z : ℂ => 1-z) (coarse x)

theorem interval (r : ℕ) [NeZero r] (t : I) :
    coordinate (edge r t) = ((t : ℝ) : ℂ) := by
  unfold coordinate coarse
  rw [edge_value,coord,OnePoint.map_some,pow_root (sub_nonneg.mpr t.property.2),OnePoint.map_some]
  simp

theorem value {x : Stable 3 r} {w y : ℂ} (h : ratios (w,y,1) = x.val) :
    coordinate x = ((1-w^r : ℂ) : OnePoint ℂ) := by
  rw [coordinate,coarse_value x h]
  change OnePoint.map _ (quot (w^r) ((1:ℂ)^r)) = _
  rw [one_pow,quot_of_ne one_ne_zero,div_one,OnePoint.map_some]

theorem ratios_exist {v : Triple} (hv : good r v) : ∃ x : Stable 3 r, x.val = ratios v := by
  obtain ⟨y,hy⟩ := coarse_onto (r:=r) (quot (v.1^r) (v.2.2^r))
  obtain ⟨w,hw,ew⟩ := represented y
  rw [coarse_value y ew] at hy
  obtain ⟨a,ha,h⟩ := same_power hv hw hy.symm
  obtain ⟨g,hg,e⟩ := root_motion h
  rw [ratios_scale _ ha,ew] at e
  exact ⟨g • y,e.symm⟩

def stableOf {v : Triple} (hv : good r v) : Stable 3 r := (ratios_exist hv).choose

theorem stableOf_val {v : Triple} (hv : good r v) : (stableOf hv).val = ratios v :=
  (ratios_exist hv).choose_spec

theorem regular {v : Triple} (hv : good r v) (a : v.1 ≠ 0) (b : v.2.1 ≠ 0)
    (d : v.2.2 ≠ 0) : stableOf hv ∈ Set.range Roots.toStable := by
  rw [smooth_iff]
  intro S hs
  obtain ⟨i,j,f⟩ := (reconstruct (stableOf hv)).at_vertex hs
  rw [← f.domain,reconstruct_coord]
  ext k
  rw [mem_support,project_finite,stableOf_val]
  simp only [Finset.mem_univ,iff_true]
  have h : pt v i j ≠ 0 := by
    rw [pt,ite_eq_right f.ne]
    split_ifs <;> assumption
  rw [ratios]
  split_ifs <;> first | exact OnePoint.coe_ne_infty _ | rw [quot_of_ne h]; exact OnePoint.coe_ne_infty _

end LeanK6.Divisibility.BoundaryRigidity.Peripheral
end
