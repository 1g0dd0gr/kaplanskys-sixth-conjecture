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

public import LeanK6.Rigidity.MotionOfMarks.MotionCarrier
public import LeanK6.Moduli.MarkedSpheres.Markings
public import LeanK6.Moduli.MarkedSpheres.Plumbing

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

structure PoleChart (T : ExpansionData z) (m : ℕ) where
  S : T.StableSections
  anchor : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card
  e : Option (Fin m) ≃ J

namespace PoleChart
variable (R : PoleChart T m) {B C P : T.Component} {i j k : Fin m} {a b d : J}

def pole := R.e none

def label (i : Fin m) := R.e (some i)

theorem label_ne_pole (i : Fin m) : R.label i ≠ R.pole :=
  R.e.injective.ne (by simp)

theorem labels : Function.Injective R.label :=
  fun _ _ h => Option.some.inj (R.e.injective h)

theorem label_of_ne (h : a ≠ R.pole) : ∃ i, R.label i = a := by
  obtain ⟨_|i,rfl⟩ := R.e.surjective a
  · exact False.elim (h rfl)
  exact ⟨i,rfl⟩

include R in
theorem length : 2 ≤ m := by
  have card := Fintype.card_congr R.e
  rw [Fintype.card_option,Fintype.card_fin] at card
  have size : 3 ≤ (Finset.univ : Finset J).card := R.anchor.trans Finset.card_image_le
  rw [Finset.card_univ] at size
  omega

def reading (B : T.Component) (a : J) : OnePoint ℂ := (R.S.central a).val B

theorem inside (h : a ∈ B.val) :
    R.reading B a = ↑(T.coeff a (T.splitDepth B.val)) := by
  rw [reading,StableSections.central_val,ite_eq_left h]

theorem outside (h : a ∉ B.val) : R.reading B a = ∞ := by
  rw [reading,StableSections.central_val,ite_eq_right h]

theorem finite (h : a ∈ B.val) : R.reading B a ≠ ∞ := by
  rw [R.inside h]
  exact OnePoint.coe_ne_infty _

theorem reading_eq (i : a ∈ B.val) (j : b ∈ B.val) :
    R.reading B a = R.reading B b ↔
    B.property.coord a 0 = B.property.coord b 0 := by
  rw [R.inside i,R.inside j,OnePoint.coe_eq_coe,
    B.property.coord_inside_zero i,B.property.coord_inside_zero j]

theorem child (p : T.Parent P.val C.val) (a : J) :
    R.reading P a = ↑p.childCoeff ↔ a ∈ C.val := by
  by_cases i : a ∈ P.val
  · rw [R.inside i,OnePoint.coe_eq_coe]
    exact ⟨fun e => by
      have eq := p.eq_filter
      exact eq.symm ▸ Finset.mem_filter.mpr ⟨i,e⟩, fun h => (p.childCoeff_eq h).symm⟩
  · rw [R.outside i]
    exact iff_of_false (OnePoint.infty_ne_coe _) (fun h => i (p.subset h))

theorem nested (i : a ∈ B.val) (j : a ∈ C.val) : B.val ⊆ C.val ∨ C.val ⊆ B.val := by
  rcases le_total (T.splitDepth B.val) (T.splitDepth C.val) with h|h
  · exact .inr (T.component_depth_le_of_inter i j h)
  · exact .inl (T.component_depth_le_of_inter j i h)

def face (B C : T.Component) : OnePoint ℂ := T.centralCopy C ∞ B

theorem above (lt : C.val ⊂ B.val) (h : a ∈ C.val) : R.reading B a = face B C := by
  have ne : B ≠ C := fun e => lt.ne (congrArg Subtype.val e.symm)
  rw [face,centralCopy,ite_eq_right ne,dite_eq_left lt]
  exact T.central_ancestor_value (R.S.central a) C (R.finite h) B lt

theorem upward (h : ¬ C.val ⊂ B.val) : face B C = ∞ := by
  simp [face,centralCopy,h]

theorem directions (ne : B ≠ C) (a : J) :
    R.reading B a = face B C ∨ R.reading C a = face C B := by
  by_cases lt : C.val ⊂ B.val
  · by_cases i : a ∈ C.val
    · exact .inl (R.above lt i)
    exact .inr ((R.outside i).trans (upward (fun h => lt.2 h.1)).symm)
  by_cases gt : B.val ⊂ C.val
  · by_cases i : a ∈ B.val
    · exact .inr (R.above gt i)
    exact .inl ((R.outside i).trans (upward lt).symm)
  by_cases i : a ∈ B.val
  · have j : a ∉ C.val := by
      intro k
      rcases nested i k with b|c
      · exact gt (Finset.ssubset_iff_subset_ne.mpr ⟨b,fun e => ne (Subtype.ext e)⟩)
      · exact lt (Finset.ssubset_iff_subset_ne.mpr ⟨c,fun e => ne (Subtype.ext e.symm)⟩)
    exact .inr ((R.outside j).trans (upward gt).symm)
  exact .inl ((R.outside i).trans (upward lt).symm)

end PoleChart

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
