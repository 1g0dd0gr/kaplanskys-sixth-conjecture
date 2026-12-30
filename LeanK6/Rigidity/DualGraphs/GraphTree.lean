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

public import LeanK6.Rigidity.DualGraphs.GraphScreen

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

theorem at_face (ne : B ≠ C) (h : R.reading B R.pole = face B C) (hi : i ∈ R.region B) :
    R.reading C (R.label i) = face C B :=
  (R.directions ne _).resolve_left fun e => R.mem.mp hi (e.trans h.symm)

theorem inclusion (ne : B ≠ C) (n : R.reading B R.pole ≠ face B C) :
    R.region C ⊂ R.region B := by
  have h := (R.directions ne R.pole).resolve_left n
  refine ⟨fun i hi => R.mem.mpr fun q => n (q.symm.trans (R.at_face ne.symm h hi)),?_⟩
  intro le
  obtain ⟨i,hi,j,hj,u⟩ := R.stable B
  exact u ((R.at_face ne.symm h (le hi)).trans (R.at_face ne.symm h (le hj)).symm)

theorem side_face (lt : R.region C ⊂ R.region B) :
    R.reading C R.pole = face C B := by
  have n : C ≠ B := fun e => lt.ne (congrArg R.region e)
  by_contra q
  exact (R.inclusion n q).2 lt.1

theorem strict_directions (lt : R.region C ⊂ R.region B) :
    R.reading B R.pole ≠ face B C := by
  obtain ⟨i,hi,_⟩ := R.stable C
  have n : C ≠ B := fun e => lt.ne (congrArg R.region e)
  exact fun q => R.mem.mp (lt.1 hi) ((R.at_face n (R.side_face lt) hi).trans q.symm)

theorem region_trichotomy (ne : B ≠ C) (hi : i ∈ R.region B) (hj : i ∈ R.region C) :
    R.region B ⊂ R.region C ∨ R.region C ⊂ R.region B := by
  by_cases h : R.reading B R.pole = face B C
  · exact .inl (R.inclusion ne.symm (fun e => R.mem.mp hj ((R.at_face ne h hi).trans e.symm)))
  exact .inr (R.inclusion ne h)

theorem region_injective : Function.Injective R.region := by
  intro B C e
  by_contra ne
  obtain ⟨i,hi,_⟩ := R.stable B
  rcases R.region_trichotomy ne hi (e ▸ hi) with l|l
  · exact l.ne e
  exact l.ne e.symm

theorem reading_constant (lt : R.region C ⊂ R.region B) (hi : i ∈ R.region C)
    (hj : j ∈ R.region C) : R.reading B (R.label i) = R.reading B (R.label j) := by
  have n : C ≠ B := fun e => lt.ne (congrArg R.region e)
  have h := R.side_face lt
  exact (R.at_face n h hi).trans (R.at_face n h hj).symm

def component (U : Finset (Fin m)) : T.Component :=
  if h : ∃ B : T.Component, R.region B = U then h.choose else T.rootComponent R.anchor

theorem component_region (B : T.Component) : R.component (R.region B) = B := by
  have h : ∃ C : T.Component, R.region C = R.region B := ⟨B,rfl⟩
  rw [component,dite_eq_left h]
  exact R.region_injective h.choose_spec

def tree : Moduli.Tree m where
  vertices := Finset.univ.image R.region
  point U i := R.screen (R.component U) i 0
  stable := by
    intro U hu
    obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨i,hi,j,hj,q⟩ := R.stable B
    rw [R.component_region]
    exact ⟨i,hi,j,hj,R.point_neq hi hj q⟩
  separates := by
    intro i j n
    obtain ⟨B,hi,hj,q⟩ := R.triple n
    refine ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ B),hi,hj,?_⟩
    rw [R.component_region]
    exact R.point_neq hi hj q
  nested := by
    intro U V hu hv i hi hj
    obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨C,_,rfl⟩ := Finset.mem_image.mp hv
    by_cases e : B = C
    · exact .inl (e ▸ Finset.Subset.rfl)
    exact (R.region_trichotomy e hi hj).imp (fun h => h.1) fun h => h.1
  constant := by
    intro U V hu hv lt i j hi hj
    obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨C,_,rfl⟩ := Finset.mem_image.mp hv
    rw [R.component_region]
    exact (R.screen_eq (lt.1 hi) (lt.1 hj)).mpr (R.reading_constant lt hi hj)

theorem point (B : T.Component) (i : Fin m) :
    R.tree.point (R.region B) i = R.screen B i 0 := by
  change R.screen (R.component (R.region B)) i 0 = _
  rw [R.component_region]

def vertices : T.Component ≃ R.tree.Vertex where
  toFun B := ⟨R.region B,Finset.mem_image_of_mem _ (Finset.mem_univ B)⟩
  invFun U := R.component U.val
  left_inv := R.component_region
  right_inv U := by
    obtain ⟨B,_,h⟩ := Finset.mem_image.mp U.property
    exact Subtype.ext (by change R.region (R.component U.val) = U.val; rw [←h,R.component_region])

theorem vertices_val (B : T.Component) : (R.vertices B).val = R.region B := rfl

end PoleChart

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
