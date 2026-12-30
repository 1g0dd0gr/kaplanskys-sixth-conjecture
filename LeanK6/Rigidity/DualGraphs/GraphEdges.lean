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

public import LeanK6.Rigidity.DualGraphs.GraphParents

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

variable (gl : SphericalChart.StableWitness.Gluing T) (s : T.Seam)

def outer : T.Component := ⟨T.parent s.val,(seam_parent gl s.property).active⟩

def inner : T.Component := ⟨s.val,seam_active gl s⟩

theorem link : T.Parent (outer gl s).val (inner gl s).val := seam_parent gl s.property

def low := if R.pole ∈ s.val then outer gl s else inner gl s

def high := if R.pole ∈ s.val then inner gl s else outer gl s

theorem oriented : R.region (R.low gl s) ⊂ R.region (R.high gl s) := by
  by_cases q : R.pole ∈ s.val
  · rw [low,high,ite_eq_left q,ite_eq_left q]
    exact R.reverse (link gl s) q
  rw [low,high,ite_eq_right q,ite_eq_right q]
  exact R.downward (link gl s) q

theorem intersects :
    ∃ x y, T.centralCopy (R.low gl s) x = T.centralCopy (R.high gl s) y := by
  have p := link gl s
  have n : outer gl s ≠ inner gl s := fun e => p.ssubset.ne (congrArg Subtype.val e.symm)
  have e : T.centralCopy (outer gl s) (↑p.childCoeff) = T.centralCopy (inner gl s) ∞ :=
    (gl.meet n _ _).mpr (Or.inl ⟨p,rfl,rfl⟩)
  by_cases q : R.pole ∈ s.val
  · rw [low,high,ite_eq_left q,ite_eq_left q]
    exact ⟨_,_,e⟩
  rw [low,high,ite_eq_right q,ite_eq_right q]
  exact ⟨_,_,e.symm⟩

def node : R.tree.Node :=
  ⟨R.vertices (R.low gl s),fun h => (R.oriented gl s).2
    (by rw [show R.region (R.low gl s) = _ from h]; exact Finset.subset_univ _)⟩

theorem parent : R.tree.parent (R.node gl s) = R.vertices (R.high gl s) := by
  obtain ⟨x,y,e⟩ := R.intersects gl s
  exact R.parent_of_meeting _ rfl (R.oriented gl s) e

theorem partition (i : Fin m) : i ∈ (R.node gl s).val.val ↔
    (R.label i ∈ s.val ↔ R.pole ∉ s.val) := by
  change i ∈ R.region (R.low gl s) ↔ _
  by_cases q : R.pole ∈ s.val
  · rw [low,ite_eq_left q,R.reversed (link gl s) q]
    simp [inner,q]
  rw [low,ite_eq_right q,R.revealed (show R.pole ∉ (inner gl s).val from q)]
  simp [inner,q]

include gl in
theorem initial (h : a ∈ s.val) : T.coeff a 0 = T.coeff (representative gl s) 0 := by
  have d : 0 < T.splitDepth s.val := by rw [← seamDial_level gl s]; exact Nat.succ_pos _
  rw [← seam_branch gl s] at h
  exact (T.branch_mem.mp h 0 d).symm

include gl R in
theorem missed (u v : T.Seam) : ∃ a, a ∉ u.val ∧ a ∉ v.val := by
  by_contra! h
  have sub : Finset.univ.image (fun a => T.coeff a 0) ⊆
      ({T.coeff (representative gl u) 0,T.coeff (representative gl v) 0} : Finset ℂ) := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    by_cases q : a ∈ u.val
    · exact Finset.mem_insert.mpr (.inl (initial gl u q))
    exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (initial gl v (h a q))))
  have e := (R.anchor.trans (Finset.card_le_card sub)).trans (Finset.card_insert_le _ _)
  rw [Finset.card_singleton] at e
  omega

theorem node_injective : Function.Injective (R.node gl) := by
  intro u v h
  have same (a : J) :
      (a ∈ u.val ↔ R.pole ∉ u.val) ↔ (a ∈ v.val ↔ R.pole ∉ v.val) := by
    by_cases n : a = R.pole
    · rw [n]; tauto
    obtain ⟨i,rfl⟩ := R.label_of_ne n
    rw [← R.partition gl u i,← R.partition gl v i,h]
  obtain ⟨a,hu,hv⟩ := R.missed gl u v
  have which : R.pole ∉ u.val ↔ R.pole ∉ v.val := by
    have e := same a
    tauto
  apply Subtype.ext
  ext i
  have e := same i
  tauto

theorem lower_exists (B : T.Component) (ne : R.region B ≠ Finset.univ) :
    ∃ s : T.Seam, R.low gl s = B := by
  by_cases h : R.pole ∈ B.val
  · have missing : ∃ i, i ∉ R.region B := by
      by_contra! he
      exact ne (Finset.eq_univ_of_forall he)
    obtain ⟨i,hi⟩ := missing
    have same := not_not.mp (R.mem.not.mp hi)
    have u : R.label i ∈ B.val := by
      by_contra out
      exact R.finite h (same.symm.trans (R.outside out))
    have p := B.property.child h
    let D := T.branch (T.splitDepth B.val + 1) R.pole
    have v : R.label i ∈ D := by
      rw [B.property.mem_child_iff_coeff_eq h u]
      rw [R.inside u,R.inside h,OnePoint.coe_eq_coe] at same
      exact same.symm
    have o : R.pole ∈ D := T.own _ _
    have act : T.Active D := p.singleton_or_active.resolve_left (by
      rintro ⟨j,e⟩
      rw [show D = {j} from e,Finset.mem_singleton] at v o
      exact R.label_ne_pole i (v.trans o.symm))
    have d : D ∈ T.seams := (seam_iff gl).mpr ⟨act,fun e =>
      p.ssubset.2 (by rw [show T.branch _ _ = _ from e]; exact Finset.subset_univ _)⟩
    refine ⟨⟨D,d⟩,?_⟩
    rw [low,ite_eq_left o]
    exact Subtype.ext p.parent_eq
  have d : B.val ∈ T.seams := (seam_iff gl).mpr
    ⟨B.property,fun e => h (e ▸ Finset.mem_univ _)⟩
  refine ⟨⟨B.val,d⟩,?_⟩
  rw [low,ite_eq_right h]
  rfl

theorem node_surjective : Function.Surjective (R.node gl) := by
  intro N
  obtain ⟨B,e⟩ := R.vertices.surjective N.val
  obtain ⟨s,h⟩ := R.lower_exists gl B (fun q =>
    N.property ((congrArg Subtype.val e.symm).trans q))
  exact ⟨s,Subtype.ext ((congrArg R.vertices h).trans e)⟩

def nodes : T.Seam ≃ R.tree.Node :=
  Equiv.ofBijective (R.node gl) ⟨R.node_injective gl,R.node_surjective gl⟩

end PoleChart

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
