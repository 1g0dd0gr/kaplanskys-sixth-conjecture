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

public import LeanK6.Rigidity.MotionOfMarks.MotionWinding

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

open Multiplicative

section
variable {H G : Type*} [AddCommGroup H] [Group G] (f : Multiplicative H →* G)
  {K : Type*}

theorem evaluated_sum (s : Finset K) (v : K → H) :
    f (ofAdd (∑ i ∈ s, v i)) = (s.toList.map (fun i => f (ofAdd (v i)))).prod := by
  have e := List.prod_toFinset (fun i => ofAdd (v i)) s.nodup_toList
  rw [Finset.toList_toFinset] at e
  rw [ofAdd_sum,e,map_list_prod,List.map_map]
  rfl

theorem evaluated_sum_congr (s : Finset K) (v w : K → H)
    (h : ∀ i ∈ s, f (ofAdd (v i)) = f (ofAdd (w i))) :
    f (ofAdd (∑ i ∈ s, v i)) = f (ofAdd (∑ i ∈ s, w i)) := by
  rw [evaluated_sum,evaluated_sum]
  apply congrArg List.prod
  exact List.map_congr_left (fun i hi => h i (Finset.mem_toList.mp hi))

theorem evaluated_sum_restrict {s t : Finset K} (st : t ⊆ s) (v : K → H)
    (h : ∀ i ∈ s, i ∉ t → f (ofAdd (v i)) = 1) :
    f (ofAdd (∑ i ∈ s, v i)) = f (ofAdd (∑ i ∈ t, v i)) := by
  have e := evaluated_sum_congr f s v (fun i => if i ∈ t then v i else 0)
    (by
      intro i hi
      by_cases u : i ∈ t
      · rw [ite_eq_left u]
      rw [ite_eq_right u,ofAdd_zero,map_one,h i hi u])
  rw [e,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr st]

theorem evaluated_sum_powers (s : Finset K) (v : K → H) (n : K → ℕ) :
    f (ofAdd (∑ i ∈ s, n i • v i)) =
      (s.toList.map (fun i => f (ofAdd (v i)) ^ n i)).prod := by
  rw [evaluated_sum]
  simp only [ofAdd_nsmul,map_pow]

theorem evaluated_sum_zpowers (s : Finset K) (v : K → H) (n : K → ℤ) :
    f (ofAdd (∑ i ∈ s, n i • v i)) =
      (s.toList.map (fun i => f (ofAdd (v i)) ^ n i)).prod := by
  rw [evaluated_sum]
  simp only [ofAdd_zsmul,map_zpow]

theorem evaluated_commute (v w : H) : Commute (f (ofAdd v)) (f (ofAdd w)) :=
  (Commute.all _ _).map f
end

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
