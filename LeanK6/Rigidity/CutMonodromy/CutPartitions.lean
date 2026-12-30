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

public import LeanK6.Rigidity.CutMonodromy.CutClassification

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Filter Set Metric Topology
open scoped Classical BigOperators Topology
open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open ColoredDisk ColoredDisk.FramedLifts Geo.Latitude
open LocalSystems.Arithmetic.Curve

namespace LabeledCut
variable {n : ℕ}

def Stable (A : LabeledCut n) := 2 ≤ A.t ∧ A.t + 2 ≤ n

abbrev Bipartition (n : ℕ) :=
  {D : Finset (Finset (Fin n)) // ∃ S : Finset (Fin n),
    2 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧ D = {S,Sᶜ}}

theorem stable_iff (A : LabeledCut n) : A.Stable ↔ 2 ≤ A.side.card ∧ 2 ≤ A.sideᶜ.card := by
  rw [Finset.card_compl,A.card,Fintype.card_fin,Stable]
  omega

def split (A : LabeledCut n) (h : A.Stable) : Bipartition n :=
  ⟨A.partition,A.side,((stable_iff A).mp h).1,((stable_iff A).mp h).2,rfl⟩

theorem realize (S : Finset (Fin n)) : ∃ A : LabeledCut n, A.a = 0 ∧ A.side = S := by
  have bound : S.card ≤ n := by simpa using Finset.card_le_univ S
  let B := first (1 : Disk n) S.card bound
  have size : B.side.card = S.card := B.card
  let e : {i // i ∈ B.side} ≃ {i // i ∈ S} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,size])
  let f := e.extendSubtype
  have move (i : Fin n) : i ∈ B.side ↔ f i ∈ S := by
    by_cases hi : i ∈ B.side
    · rw [iff_true_intro hi,true_iff]
      change e.extendSubtype i ∈ S
      rw [Equiv.extendSubtype_apply_of_mem e i hi]
      exact (e ⟨i,hi⟩).property
    · rw [iff_false_intro hi,false_iff]
      change e.extendSubtype i ∉ S
      rw [Equiv.extendSubtype_apply_of_not_mem e i hi]
      exact (e.toCompl ⟨i,hi⟩).property
  refine ⟨first (positive f) S.card bound,rfl,?_⟩
  ext i
  have h := move (f.symm i)
  rw [Equiv.apply_symm_apply] at h
  simp only [first_mem,positions_positive]
  simp only [B,first_mem,map_one] at h
  exact h

theorem represents (D : Bipartition n) :
    ∃ A : LabeledCut n, A.Stable ∧ A.a = 0 ∧ A.partition = D.val := by
  obtain ⟨S,hS,hT,e⟩ := D.property
  obtain ⟨A,h,s⟩ := realize S
  refine ⟨A,?_,h,?_⟩
  · rw [stable_iff,s]
    exact ⟨hS,hT⟩
  · rw [partition,s,e]

def standard (D : Bipartition n) := (represents D).choose

theorem standard_stable (D : Bipartition n) : (standard D).Stable :=
  (represents D).choose_spec.1

theorem standard_partition (D : Bipartition n) : (standard D).partition = D.val :=
  (represents D).choose_spec.2.2

end LabeledCut

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
