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

public import LeanK6.Rigidity.DualGraphs.GraphEdges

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

def carrier (a : J) := R.S.carrier gl R.anchor a

theorem carrier_eq (a : J) : (R.carrier gl a).val = T.terminal R.anchor a := by
  rw [carrier,StableSections.carrier_eq]
  rfl

theorem carrier_mem (a : J) : a ∈ (R.carrier gl a).val := by
  rw [R.carrier_eq]
  exact T.mem_terminal R.anchor a

theorem distinct (a b : J) (h : b ≠ a) :
    R.reading (R.carrier gl a) b ≠ R.reading (R.carrier gl a) a := by
  let C := R.carrier gl a
  have ha : a ∈ C.val := R.carrier_mem gl a
  have tr : T.Parent C.val {a} := by
    rw [show C.val = _ from R.carrier_eq gl a]
    exact T.terminal_parent R.anchor a
  by_cases hb : b ∈ C.val
  · rw [R.inside hb,R.inside ha,ne_eq,OnePoint.coe_eq_coe]
    intro eq
    have t : b ∈ ({a} : Finset J) := by
      have s := tr.eq_filter
      rw [s]
      exact Finset.mem_filter.mpr ⟨hb,eq.trans (tr.childCoeff_eq (Finset.mem_singleton_self a)).symm⟩
    exact h (Finset.mem_singleton.mp t)
  rw [R.outside hb]
  exact (R.finite ha).symm

theorem carrier_visible (i : Fin m) : i ∈ R.region (R.carrier gl (R.label i)) :=
  R.mem.mpr (R.distinct gl _ _ (R.label_ne_pole i).symm).symm

theorem leaf (i : Fin m) :
    R.tree.leaf R.length i = R.vertices (R.carrier gl (R.label i)) := by
  let C := R.carrier gl (R.label i)
  let U := R.tree.leaf R.length i
  obtain ⟨B,e⟩ := R.vertices.surjective U
  have hi : i ∈ R.region B := by
    rw [← R.vertices_val,e]
    exact R.tree.mem_leaf R.length i
  have le : R.region B ⊆ R.region C := by
    rw [← R.vertices_val,e]
    exact R.tree.leaf_le R.length (V:=R.vertices C) (R.carrier_visible gl i)
  change U = R.vertices C
  rw [← e]
  apply congrArg R.vertices
  by_contra n
  have lt := Finset.ssubset_iff_subset_ne.mpr ⟨le,R.region_injective.ne n⟩
  have single (j) (hj : j ∈ R.region B) : j = i := by
    by_contra ne
    exact R.distinct gl _ _ (R.labels.ne ne) (R.reading_constant lt hj hi)
  obtain ⟨a,ha,b,hb,q⟩ := R.stable B
  exact q (congrArg (fun k => R.reading B (R.label k)) ((single a ha).trans (single b hb).symm))

theorem top :
    R.tree.top R.length = R.vertices (R.carrier gl R.pole) := by
  apply Subtype.ext
  exact (Finset.eq_univ_of_forall fun i =>
    R.mem.mpr (R.distinct gl _ _ (R.label_ne_pole i))).symm

theorem platform (a : J) :
    R.tree.platform R.length (R.e.symm a) = R.vertices (R.carrier gl a) := by
  obtain ⟨_|i,rfl⟩ := R.e.surjective a
  · rw [Equiv.symm_apply_apply]
    exact R.top gl
  rw [Equiv.symm_apply_apply]
  exact R.leaf gl i

def basis (a : J) := R.tree.marking R.length (R.e.symm a)

theorem basis_fork (a : J) : R.tree.Fork (R.region (R.carrier gl a)) (R.basis a).a (R.basis a).b := by
  have f := Moduli.Tree.anchors (R.tree.platform R.length (R.e.symm a))
  change R.tree.Fork (R.tree.platform R.length (R.e.symm a)).val (R.basis a).a (R.basis a).b at f
  rw [R.platform gl a] at f
  exact f

end PoleChart

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
