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

public import LeanK6.Rigidity.MotionOfMarks.MotionNodes

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900

namespace LeanK6.PeriodMaps.Sphere.Geo
open Filter Set Metric Topology
open scoped Classical OnePoint BigOperators Topology unitInterval
open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Rotate Cluster

namespace Cluster.ExpansionData
variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} (T : ExpansionData z)

def dates (C : Finset J) : Finset (Fin T.degree) :=
  Finset.univ.filter (fun k => k.val + 1 ∈ T.branchLevels C)

def supported : Finset T.Knob :=
  Finset.univ.filter (fun k => k.2 ∈ T.seams ∧ k.1 ∈ T.dates k.2)

variable {T} {k : Fin T.degree} {C : Finset J} {i : J}

theorem mem_dates : k ∈ T.dates C ↔ ∃ i, T.branch (k.val + 1) i = C := by
  simp only [dates,Finset.mem_filter,Finset.mem_univ,true_and,mem_branchLevels]
  exact and_iff_right k.isLt

theorem mem_supported (k : T.Knob) :
    k ∈ T.supported ↔ k.2 ∈ T.seams ∧ k.1 ∈ T.dates k.2 := by simp [supported]

theorem match_branch {k : T.Knob} : T.matchAt k i ↔ T.branch (k.1.val + 1) i = k.2 :=
  ⟨fun e => congrArg Prod.snd e, fun e => Prod.ext rfl e⟩

theorem matched {k : T.Knob} (h : k.1 ∈ T.dates k.2) : T.matchAt k i ↔ i ∈ k.2 := by
  obtain ⟨j,g⟩ := mem_dates.mp h
  rw [match_branch]
  exact ⟨fun e => e ▸ T.own _ i, fun t => T.branch_recenter g t⟩

theorem sum_supported {H : Type*} [AddCommMonoid H] (f : T.Knob → H) :
    ∑ k ∈ T.supported, f k = ∑ C ∈ T.seams, ∑ k ∈ T.dates C, f (k,C) := by
  rw [supported,Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_comm]
  rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun C => C ∈ T.seams)]
  · simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
    refine Finset.sum_congr rfl fun C h => ?_
    simp only [h,true_and]
    rw [← Finset.sum_filter]
    simp
  · intro C _ u
    by_contra g
    exact u (by simp [g])

variable (gl : SphericalChart.StableWitness.Gluing T)
include gl

theorem card_dates (h : C ∈ T.seams) : (T.dates C).card = T.contact C := by
  rw [← contact_levels gl h]
  refine Finset.card_bij (fun k _ => k.val + 1) ?_ ?_ ?_
  · intro k e
    exact (Finset.mem_filter.mp e).2
  · intro k _ l _ e
    exact Fin.ext (Nat.succ.inj e)
  intro n hn
  have d := (T.mem_branchLevels.mp hn).1
  have u := (Finset.mem_Ioc.mp (((seam_parent gl h).levels_eq_Ioc
    ((seam_iff gl).mp h).1) ▸ hn)).1
  let k : Fin T.degree := ⟨n-1,by omega⟩
  refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
  · simpa only [k,Nat.sub_add_cancel (show 1 ≤ n by omega)] using! hn
  · change n-1+1 = n
    omega

theorem main_exists (h : C ∈ T.seams) :
    ∃ k ∈ T.dates C, k.val + 1 = T.splitDepth C := by
  have d := (seam_iff gl).mp h |>.1
  have u := d.splitDepth_le
  have l : 0 < T.splitDepth C := Nat.pos_of_ne_zero fun e =>
    ((contact_positive gl h).ne' (by rw [contact,e,Nat.zero_sub]))
  let k : Fin T.degree := ⟨T.splitDepth C - 1,by omega⟩
  have g : k.val + 1 = T.splitDepth C := Nat.sub_add_cancel l
  refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,g⟩
  rw [g]
  exact d.splitDepth_mem

theorem nontrivial_supported (A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card)
    (k : T.Knob) (h : T.matchAt k i) (e : 2 ≤ k.2.card) : k ∈ T.supported := by
  have g := match_branch.mp h
  have t : k.1 ∈ T.dates k.2 := mem_dates.mpr ⟨i,g⟩
  refine (mem_supported _).mpr ⟨(seam_iff gl).mpr ⟨⟨e,_,k.1.isLt,i,g⟩,?_⟩,t⟩
  intro l
  have f := (Finset.mem_filter.mp t).2
  rw [l,T.root_levels A,Finset.mem_singleton] at f
  exact Nat.succ_ne_zero _ f

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
