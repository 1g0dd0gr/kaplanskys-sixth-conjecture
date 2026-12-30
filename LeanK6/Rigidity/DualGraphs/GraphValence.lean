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

public import LeanK6.Rigidity.DualGraphs.GraphProjection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 190000

namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
open Filter Set Metric Topology
open scoped Classical OnePoint BigOperators Topology
open LeanK6.Divisibility Moduli
variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} {T : ExpansionData z} {m : ℕ}

namespace PoleChart
variable (R : PoleChart T m) {B C P : T.Component} {i j k : Fin m} {a b d : J}

def region (B : T.Component) := Finset.univ.filter fun i : Fin m =>
  R.reading B (R.label i) ≠ R.reading B R.pole

theorem mem : i ∈ R.region B ↔ R.reading B (R.label i) ≠ R.reading B R.pole :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem valence (B : T.Component) : 3 ≤ (Finset.univ.image (R.reading B)).card := by
  let F := B.val.image (fun a => T.coeff a (T.splitDepth B.val))
  let F' := F.image ((↑) : ℂ → OnePoint ℂ)
  have card : F'.card = (T.children B.val).card :=
    (Finset.card_image_of_injective F OnePoint.coe_injective).trans B.property.card_children_eq.symm
  have sub : F' ⊆ Finset.univ.image (R.reading B) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,R.inside ha⟩
  have h := T.stable_valence R.anchor B.property
  rw [← card] at h
  by_cases r : B.val = Finset.univ
  · rw [ite_eq_left r,Nat.add_zero] at h
    exact h.trans (Finset.card_le_card sub)
  rw [ite_eq_right r] at h
  have u : ∃ a, a ∉ B.val := by
    by_contra! hu
    exact r (Finset.eq_univ_of_forall hu)
  obtain ⟨a,ha⟩ := u
  have ne : ∞ ∉ F' := by
    intro e
    obtain ⟨x,_,eq⟩ := Finset.mem_image.mp e
    exact OnePoint.coe_ne_infty x eq
  rw [← Finset.card_insert_of_notMem ne] at h
  exact h.trans (Finset.card_le_card (Finset.insert_subset
    (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,R.outside ha⟩) sub))

theorem stable (B : T.Component) :
    ∃ i ∈ R.region B, ∃ j ∈ R.region B,
      R.reading B (R.label i) ≠ R.reading B (R.label j) := by
  have in₀ : R.reading B R.pole ∈ Finset.univ.image (R.reading B) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have size : 1 < ((Finset.univ.image (R.reading B)).erase (R.reading B R.pole)).card := by
    rw [Finset.card_erase_of_mem in₀]
    have := R.valence B
    omega
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp size
  obtain ⟨n₁,h₁⟩ := Finset.mem_erase.mp hx
  obtain ⟨n₂,h₂⟩ := Finset.mem_erase.mp hy
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h₁
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h₂
  obtain ⟨i,rfl⟩ := R.label_of_ne (fun e => n₁ (congrArg (R.reading B) e))
  obtain ⟨j,rfl⟩ := R.label_of_ne (fun e => n₂ (congrArg (R.reading B) e))
  exact ⟨i,R.mem.mpr n₁,j,R.mem.mpr n₂,ne⟩

theorem split_pair (ne : a ≠ b) :
    ∃ C : T.Component, a ∈ C.val ∧ b ∈ C.val ∧ R.reading C a ≠ R.reading C b := by
  obtain ⟨C,hC,i,j,k⟩ := T.componentSection_separates a b ne
  exact ⟨⟨C,hC⟩,i,j,k⟩

theorem coincide_at (lt : C.val ⊂ B.val) (ha : a ∈ C.val) (hb : b ∈ C.val) :
    R.reading B a = R.reading B b :=
  (R.above lt ha).trans (R.above lt hb).symm

theorem refine_pair (ne : a ≠ b) (ha : a ∈ B.val) (hb : b ∈ B.val)
    (same : R.reading B a = R.reading B b) :
    ∃ C : T.Component, C.val ⊂ B.val ∧ a ∈ C.val ∧ b ∈ C.val ∧ R.reading C a ≠ R.reading C b := by
  obtain ⟨C,i,j,u⟩ := R.split_pair ne
  have q : ¬ B.val ⊆ C.val := by
    intro e
    by_cases r : B.val = C.val
    · have f : B = C := Subtype.ext r
      exact u (f ▸ same)
    exact u (R.coincide_at (Finset.ssubset_iff_subset_ne.mpr ⟨e,r⟩) ha hb)
  exact ⟨C,⟨(nested ha i).resolve_left q,q⟩,i,j,u⟩

theorem finer (i j : Fin m) (hi : R.label i ∈ B.val)
    (ne : R.reading B (R.label i) ≠ R.reading B (R.label j)) (no : i ∉ R.region B) :
    ∃ C : T.Component, i ∈ R.region C ∧ j ∈ R.region C ∧
      R.reading C (R.label i) ≠ R.reading C (R.label j) := by
  have same := not_not.mp (R.mem.not.mp no)
  have h : R.pole ∈ B.val := by
    by_contra out
    exact R.finite hi (same.trans (R.outside out))
  obtain ⟨C,lt,u,v,q⟩ := R.refine_pair (R.label_ne_pole i) hi h same
  have outside : R.label j ∉ C.val := fun hj => ne (R.coincide_at lt u hj)
  refine ⟨C,R.mem.mpr q,R.mem.mpr ?_,?_⟩
  · rw [R.outside outside]
    exact (R.finite v).symm
  rw [R.outside outside]
  exact R.finite u

theorem triple (ne : i ≠ j) :
    ∃ C : T.Component, i ∈ R.region C ∧ j ∈ R.region C ∧
      R.reading C (R.label i) ≠ R.reading C (R.label j) := by
  obtain ⟨B,hi,hj,q⟩ := R.split_pair (R.labels.ne ne)
  by_cases u : i ∈ R.region B
  · by_cases v : j ∈ R.region B
    · exact ⟨B,u,v,q⟩
    obtain ⟨C,g,f,r⟩ := R.finer j i hj q.symm v
    exact ⟨C,f,g,r.symm⟩
  exact R.finer i j hi q u

end PoleChart

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
