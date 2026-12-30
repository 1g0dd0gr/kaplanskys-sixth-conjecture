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

public import LeanK6.Rigidity.DualGraphs.GraphTree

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

theorem face_value (ne : B ≠ C) (x : OnePoint ℂ) : T.centralCopy C x B = face B C := by
  simp only [face,centralCopy,ite_eq_right ne]

include R in
theorem toward_child (p : T.Parent P.val C.val) :
    face P C = ↑p.childCoeff := by
  obtain ⟨a,ha⟩ := C.property.nonempty
  exact (R.above p.ssubset ha).symm.trans ((R.child p a).mpr ha)

theorem downward (p : T.Parent P.val C.val) (h : R.pole ∉ C.val) :
    R.region C ⊂ R.region P := by
  have n : P ≠ C := fun e => p.ssubset.ne (congrArg Subtype.val e.symm)
  apply R.inclusion n
  rw [R.toward_child p]
  exact (R.child p _).not.mpr h

theorem reverse (p : T.Parent P.val C.val) (h : R.pole ∈ C.val) :
    R.region P ⊂ R.region C := by
  have n : C ≠ P := fun e => p.ssubset.ne (congrArg Subtype.val e)
  apply R.inclusion n
  rw [upward (fun e => p.ssubset.2 e.1)]
  exact R.finite h

theorem revealed (h : R.pole ∉ C.val) (i : Fin m) :
    i ∈ R.region C ↔ R.label i ∈ C.val := by
  refine ⟨R.inside_of_pole_outside h,fun k => R.mem.mpr ?_⟩
  rw [R.outside h]
  exact R.finite k

theorem reversed (p : T.Parent P.val C.val) (h : R.pole ∈ C.val) (i : Fin m) :
    i ∈ R.region P ↔ R.label i ∉ C.val := by
  rw [R.mem,(R.child p _).mpr h]
  exact (R.child p _).not

theorem no_middle {x y : OnePoint ℂ}
    (meet : T.centralCopy C x = T.centralCopy P y) (above : R.region C ⊂ R.region B) :
    R.region P ⊆ R.region B := by
  by_cases n : B = P
  · rw [n]
  have u : B ≠ C := fun e => above.ne (congrArg R.region e.symm)
  have e : face B C = face B P :=
    (face_value u x).symm.trans ((congrFun meet B).trans (face_value n y))
  have d := R.strict_directions above
  rw [e] at d
  exact (R.inclusion n d).1

theorem parent_of_meeting (N : R.tree.Node) (low : N.val = R.vertices C)
    (lt : R.region C ⊂ R.region P) {x y : OnePoint ℂ}
    (meet : T.centralCopy C x = T.centralCopy P y) : R.tree.parent N = R.vertices P := by
  have e : N.val.val = R.region C := congrArg Subtype.val low
  have d := R.tree.parent_above N
  rw [e] at d
  refine Subtype.ext (Finset.Subset.antisymm (R.tree.parent_le N (by rw [e]; exact lt)) ?_)
  obtain ⟨B,f⟩ := R.vertices.surjective (R.tree.parent N)
  rw [← f] at d ⊢
  exact R.no_middle meet d

end PoleChart

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
