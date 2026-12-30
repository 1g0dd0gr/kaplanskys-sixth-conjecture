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

public import LeanK6.Rigidity.MotionOfMarks.MotionAnnulus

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

variable (gl : SphericalChart.StableWitness.Gluing T)
  (C : T.Seam) {r : ℝ} (a : T.Thin r)

def seamCenter (r : ℝ) : ℂ := Thin.focus (r:=r) (seamDial gl C)

def seamRadius (C : T.Seam) (r : ℝ) : ℝ := T.sizeAt r (T.splitDepth C.val)

def seamBand (r : ℝ) := Annular.band (seamCenter gl C r) (seamRadius C r)

theorem seamBand_eq (r : ℝ) :
    seamBand gl C r = Annular.band
      (T.leaf r 1 (representative gl C) (T.splitDepth C.val)) (T.sizeAt r (T.splitDepth C.val)) := by
  rw [seamBand,seamCenter,seam_focus,seamRadius]

include gl in
theorem seam_sides (A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card) :
    2 ≤ C.val.card ∧ 2 ≤ C.valᶜ.card := by
  refine ⟨(seam_active gl C).1,?_⟩
  let i := representative gl C
  have own : T.branch (T.splitDepth C.val) i = C.val := seam_branch gl C
  have pos : 0 < T.splitDepth C.val := by rw [←seamDial_level gl C]; exact Nat.succ_pos _
  have sub : (Finset.univ.image (fun j => T.coeff j 0)) ⊆
      insert (T.coeff i 0) (C.valᶜ.image (fun j => T.coeff j 0)) := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    by_cases hj : j ∈ C.val
    · rw [←own] at hj
      exact Finset.mem_insert.mpr (Or.inl (T.branch_mem.mp hj 0 pos).symm)
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨j,Finset.mem_compl.mpr hj,rfl⟩))
  have u := A.trans (Finset.card_le_card sub)
  have g := u.trans (Finset.card_insert_le _ _)
  have v : (C.valᶜ.image (fun j => T.coeff j 0)).card ≤ C.valᶜ.card := Finset.card_image_le
  omega

include a

theorem seam_inside {i : J} (h : i ∈ C.val) :
    dist (T.crown r 1 i) (seamCenter gl C r) < seamRadius C r / 2 := by
  rw [seamCenter,seam_focus,seamRadius]
  have b := a.inside 1 (i:=representative gl C) (j:=i)
    (Nat.le_succ_of_le (seam_active gl C).splitDepth_le) (by rw [seam_branch]; exact h)
  linarith [a.radius_pos (T.splitDepth C.val)]

theorem seam_outside {i : J} (h : i ∉ C.val) :
    seamRadius C r < dist (T.crown r 1 i) (seamCenter gl C r) := by
  rw [seamCenter,seam_focus,seamRadius]
  have b := a.outside 1 (i:=representative gl C) (j:=i)
    (Nat.le_succ_of_le (seam_active gl C).splitDepth_le) (by rw [seam_branch]; exact h)
  linarith [a.radius_pos (T.splitDepth C.val)]

variable {C} {D : T.Seam}

theorem band_nested (h : C.val ⊂ D.val) :
    Disjoint (seamBand gl C r) (seamBand gl D r) := by
  have u : T.splitDepth D.val < T.splitDepth C.val := T.component_ssubset_depth
    (C:=⟨C.val,seam_active gl C⟩) (D:=⟨D.val,seam_active gl D⟩) h
  let i := representative gl C
  let j := representative gl D
  have t : i ∈ T.branch (T.splitDepth D.val) j := by
    rw [seam_branch]
    exact h.subset (representative_mem gl C)
  have d := a.tail 1 i u.le (Nat.le_succ_of_le (seam_active gl C).splitDepth_le)
  rw [← dist_eq_norm,←T.leaf_eq (T.branch_mem.mp t)] at d
  have l : T.sizeAt r (T.splitDepth D.val+1) < T.sizeAt r (T.splitDepth D.val)/4 := by
    have f := mul_lt_mul_of_pos_left a.small (a.radius_pos (T.splitDepth D.val))
    unfold sizeAt at *
    rw [pow_succ]
    linarith
  have k := (a.shrink (Nat.succ_le_of_lt u)).trans_lt l
  rw [seamBand_eq,seamBand_eq,Set.disjoint_left]
  intro x hx hy
  have e := dist_triangle x (T.leaf r 1 i (T.splitDepth C.val)) (T.leaf r 1 j (T.splitDepth D.val))
  linarith only [d,e,k,hx.2,hy.1,a.radius_pos (T.splitDepth D.val)]

theorem band_separate (h : Disjoint C.val D.val) :
    Disjoint (seamBand gl C r) (seamBand gl D r) := by
  have b := a.separate 1 (Nat.le_succ_of_le (seam_active gl C).splitDepth_le)
    (Nat.le_succ_of_le (seam_active gl D).splitDepth_le)
    (i:=representative gl C) (j:=representative gl D) (by rw [seam_branch,seam_branch]; exact h)
  rw [seamBand_eq,seamBand_eq,Set.disjoint_left]
  intro x hx hy
  exact Set.disjoint_left.mp b (mem_closedBall.mpr hx.2) (mem_closedBall.mpr hy.2)

theorem bands_disjoint : Pairwise (fun C D : T.Seam =>
    Disjoint (seamBand gl C r) (seamBand gl D r)) := by
  intro C D n
  have ne : C.val ≠ D.val := fun e => n (Subtype.ext e)
  rcases disjoint_or_nested gl C.property D.property with h|h|h
  · exact band_separate gl a h
  · exact band_nested gl a (Finset.ssubset_iff_subset_ne.mpr ⟨h,ne⟩)
  exact (band_nested gl (C:=D) (D:=C) a (Finset.ssubset_iff_subset_ne.mpr ⟨h,Ne.symm ne⟩)).symm

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
