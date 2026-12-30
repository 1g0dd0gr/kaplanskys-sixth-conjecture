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

public import LeanK6.Rigidity.MotionOfMarks.MotionVectors
public import LeanK6.Rigidity.MotionOfMarks.MotionSums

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
variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} {T : ExpansionData z}

variable (gl : SphericalChart.StableWitness.Gluing T)
 (A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card)
 {G : Type*} [Group G] (f : Multiplicative T.PhaseVector →* G)
 (trivialAxis : ∀ k ∉ T.supported, f (ofAdd (positionVector k)) = 1)
 (repeated : ∀ C : T.Seam, ∀ k ∈ T.dates C.val,
   f (ofAdd (positionVector (T:=T) (k,C.val))) =
     f (ofAdd (positionVector (seamDial gl C))))

include trivialAxis repeated

theorem group_positions :
    f (ofAdd (1,0)) =
      f (ofAdd (∑ C : T.Seam, T.contact C.val • positionVector (seamDial gl C))) := by
  rw [←all_positions]
  have h := evaluated_sum_restrict f (Finset.subset_univ T.supported)
    positionVector (fun i _ => trivialAxis i)
  rw [h,sum_supported,Finset.sum_subtype T.seams (fun _ => Iff.rfl)]
  apply evaluated_sum_congr
  intro C _
  rw [←card_dates gl C.property,←Finset.sum_const]
  exact evaluated_sum_congr f _ _ _ (repeated C)

def powers {K : Type} [Fintype K] (g : K → G) (n : K → ℕ) : List G :=
  (Finset.univ : Finset K).toList.map (fun i => g i ^ n i)

def zpowers {K : Type} [Fintype K] (g : K → G) (n : K → ℤ) : List G :=
  (Finset.univ : Finset K).toList.map (fun i => g i ^ n i)

theorem grouped_product (b : J → ℤ) :
    f (ofAdd (1,b + T.depthVector A)) =
      (powers (fun C : T.Seam => f (ofAdd (edgeVector gl C))) (fun C => T.contact C.val) ++
        zpowers (fun i => f (ofAdd (markVector T i))) b).prod := by
  rw [List.prod_append]
  change _ =
    ((Finset.univ : Finset T.Seam).toList.map
      (fun C => f (ofAdd (edgeVector gl C)) ^ T.contact C.val)).prod *
    ((Finset.univ : Finset J).toList.map
      (fun i => f (ofAdd (markVector T i)) ^ b i)).prod
  rw [←evaluated_sum_powers f _ (edgeVector gl) (fun C => T.contact C.val),
    ←evaluated_sum_zpowers f _ (markVector T) b,←map_mul,←ofAdd_add,
    assembled_vectors gl A,ofAdd_add,map_mul,←group_positions gl f trivialAxis repeated,
    ←map_mul,←ofAdd_add]
  simp [frameVector]

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
