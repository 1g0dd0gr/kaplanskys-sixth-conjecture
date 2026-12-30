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

public import LeanK6.Rigidity.MotionOfMarks.MotionCenters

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
variable {r : ℝ} (a : T.Thin r) {m : ℕ} (e : Fin m ≃ J)

variable {k l : T.Knob}

theorem selection_iff (h : k.1 ∈ T.dates k.2) (i : Fin m) :
    i ∈ Thin.selection e k ↔ e i ∈ k.2 := by
  simp only [Thin.selection,Finset.mem_filter,Finset.mem_univ,true_and,matched h]

theorem focus_separates (k : T.Knob) :
    separatesAt (Thin.selection e k) (a.orbit e 1) (Thin.focus (r:=r) k) := by
  intro i hi j hj
  have w : ∃ v, T.matchAt k v := ⟨e i,(Finset.mem_filter.mp hi).2⟩
  have u := (a.disk e k w).property i
  have v := (a.disk e k w).property j
  rw [regions,ite_eq_left hi,mem_ball,dist_eq_norm] at u
  rw [regions,ite_eq_right hj] at v
  exact lt_trans u v

theorem axis_rotation (k : T.Knob) (t : I) :
    ((spoke k).map (a.orbit e).continuous t).val =
      coordinate (Thin.selection e k) (Thin.focus (r:=r) k) (positiveCircle t) (a.orbit e 1) := by
  funext i
  change (a.orbit e (spoke k t)).val i = _
  rw [spoke_val,a.rotates]

theorem axis_equal (h : Thin.selection e k = Thin.selection e l) :
    push (a.orbit e).continuous 1 (loop (spoke k)) =
      push (a.orbit e).continuous 1 (loop (spoke l)) := by
  have c := focus_separates a e k
  have u := axis_rotation a e k
  rw [h] at c u
  rw [push_loop,push_loop]
  exact center_motion c (focus_separates a e l) _ _ u (axis_rotation a e l)

theorem singleton_null {i : Fin m}
    (h : ∀ j ∈ Thin.selection e k, j = i) :
    push (a.orbit e).continuous 1 (loop (spoke k)) = 1 := by
  let x := a.orbit e 1
  have sep : separatesAt (Thin.selection e k) x (x.val i) := by
    intro l hl j hj
    obtain rfl := h l hl
    rw [sub_self,norm_zero]
    exact norm_sub_pos_iff.mpr (fun eq => hj (x.property eq ▸ hl))
  rw [push_loop,← PathClasses.refl x]
  apply center_motion (focus_separates a e k) sep _ _ (axis_rotation a e k)
  intro t
  funext j
  change x.val j = coordinate _ _ _ x j
  rw [coordinate]
  split
  · rename_i g
    rw [h j g,sub_self,mul_zero,add_zero]
  · rfl

theorem axis_trivial (gl : SphericalChart.StableWitness.Gluing T)
    (A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card)
    (h : k ∉ T.supported) : push (a.orbit e).continuous 1 (loop (spoke k)) = 1 := by
  by_cases occ : ∃ v, T.matchAt k v
  · obtain ⟨i,g⟩ := occ
    refine singleton_null a e (i:=e.symm i) ?_
    have t : k.1 ∈ T.dates k.2 := mem_dates.mpr ⟨i,match_branch.mp g⟩
    have u := not_le.mp (show ¬2 ≤ k.2.card from fun u => h (nontrivial_supported gl A k g u))
    intro j hj
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact Finset.card_le_one.mp (Nat.le_of_lt_succ u)
      _ ((selection_iff e t j).mp hj) _ ((matched t).mp g)
  rw [push_loop,a.idle e k occ,PathClasses.refl]

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
