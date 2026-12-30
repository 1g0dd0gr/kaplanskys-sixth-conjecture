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

public import LeanK6.Rigidity.MotionOfMarks.MotionAxis

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo
open Filter Set Metric Topology
open scoped Classical OnePoint BigOperators Topology unitInterval
open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Rotate Cluster

namespace Cluster.ExpansionData
variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} {T : ExpansionData z}

abbrev Seam (T : ExpansionData z) := ↥T.seams

variable (gl : SphericalChart.StableWitness.Gluing T) (C : T.Seam)

def seamDial : T.Knob := ((main_exists gl C.property).choose,C.val)

theorem seamDial_mem : (seamDial gl C).1 ∈ T.dates C.val :=
  (main_exists gl C.property).choose_spec.1

theorem seamDial_level : (seamDial gl C).1.val + 1 = T.splitDepth C.val :=
  (main_exists gl C.property).choose_spec.2

include gl in
theorem seam_active : T.Active C.val := ((seam_iff gl).mp C.property).1

theorem seamDial_hit : ∃ i, T.matchAt (seamDial gl C) i := by
  obtain ⟨i,g⟩ := mem_dates.mp (seamDial_mem gl C)
  exact ⟨i,match_branch.mpr g⟩

def representative := (seamDial_hit gl C).choose

theorem seam_branch :
    T.branch (T.splitDepth C.val) (representative gl C) = C.val := by
  rw [←seamDial_level gl C]
  exact match_branch.mp (seamDial_hit gl C).choose_spec

theorem representative_mem : representative gl C ∈ C.val :=
  (matched (k:=seamDial gl C) (seamDial_mem gl C)).mp (seamDial_hit gl C).choose_spec

theorem seam_focus (r : ℝ) :
    Thin.focus (r:=r) (seamDial gl C) =
      T.leaf r 1 (representative gl C) (T.splitDepth C.val) := by
  rw [Thin.focus,dite_eq_left (seamDial_hit gl C),seamDial_level]
  rfl

theorem seam_selection {m : ℕ} (e : Fin m ≃ J) (i : Fin m) :
    i ∈ Thin.selection e (seamDial gl C) ↔ e i ∈ C.val :=
  selection_iff e (k:=seamDial gl C) (seamDial_mem gl C) i

theorem seam_axis {r : ℝ} (a : T.Thin r) {m : ℕ} (e : Fin m ≃ J)
    (k : Fin T.degree) (hk : k ∈ T.dates C.val) :
    push (a.orbit e).continuous 1 (loop (spoke (k,C.val))) =
      push (a.orbit e).continuous 1 (loop (spoke (seamDial gl C))) := by
  apply axis_equal
  exact Finset.ext (fun i => (selection_iff e (k:=(k,C.val)) hk i).trans
    (seam_selection gl C e i).symm)

def seamCircle (r : ℝ) : Set ℂ :=
  Metric.sphere (Thin.focus (r:=r) (seamDial gl C)) (T.sizeAt r (T.splitDepth C.val))

theorem seamCircle_eq (r : ℝ) : seamCircle gl C r =
    Metric.sphere (T.leaf r 1 (representative gl C) (T.splitDepth C.val))
      (T.sizeAt r (T.splitDepth C.val)) := by
  rw [seamCircle,seam_focus]

variable {C} {r : ℝ} (a : T.Thin r) {D : T.Seam}
include a

theorem circle_nested (h : C.val ⊂ D.val) :
    Disjoint (seamCircle gl C r) (seamCircle gl D r) := by
  have u := T.component_ssubset_depth
    (C:=⟨C.val,seam_active gl C⟩) (D:=⟨D.val,seam_active gl D⟩) h
  have t : representative gl C ∈ T.branch (T.splitDepth D.val) (representative gl D) := by
    rw [seam_branch]
    exact h.subset (representative_mem gl C)
  have l := a.nested 1 u (Nat.le_succ_of_le (seam_active gl C).splitDepth_le) t
  rw [seamCircle_eq,seamCircle_eq,Set.disjoint_left]
  intro x hx hy
  exact (mem_ball.mp (l (mem_closedBall.mpr (mem_sphere.mp hx).le))).ne (mem_sphere.mp hy)

theorem circle_separate (h : Disjoint C.val D.val) :
    Disjoint (seamCircle gl C r) (seamCircle gl D r) := by
  have b := a.separate 1 (Nat.le_succ_of_le (seam_active gl C).splitDepth_le)
    (Nat.le_succ_of_le (seam_active gl D).splitDepth_le)
    (i:=representative gl C) (j:=representative gl D) (by rw [seam_branch,seam_branch]; exact h)
  rw [seamCircle_eq,seamCircle_eq,Set.disjoint_left]
  intro x hx hy
  exact Set.disjoint_left.mp b (mem_closedBall.mpr (mem_sphere.mp hx).le)
    (mem_closedBall.mpr (mem_sphere.mp hy).le)

theorem circles_disjoint : Pairwise (fun C D : T.Seam =>
    Disjoint (seamCircle gl C r) (seamCircle gl D r)) := by
  intro C D n
  have ne : C.val ≠ D.val := fun e => n (Subtype.ext e)
  rcases disjoint_or_nested gl C.property D.property with h|h|h
  · exact circle_separate gl a h
  · exact circle_nested gl a (Finset.ssubset_iff_subset_ne.mpr ⟨h,ne⟩)
  exact (circle_nested gl (C:=D) (D:=C) a (Finset.ssubset_iff_subset_ne.mpr ⟨h,Ne.symm ne⟩)).symm

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
