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

public import LeanK6.Rigidity.CutMonodromy.CutPresentation
public import LeanK6.Rigidity.Cohomology.Sphere.SphereComparison
public import LeanK6.Rigidity.Cohomology.Sphere.Fiber

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 5000

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical

variable {α : Type*} (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))

theorem liftDisk (x : FramedLifts.Γ p) :
    ∃ g : young p.get, ∃ A : Representative p g, diskElement p A = x := by
  obtain ⟨⟨g,w⟩,rfl⟩ :=
    (close_bijective (FramedLifts.deck p) (Special.affineSource p)).surjective x
  obtain ⟨a,rfl⟩ := Quotient.exists_rep w
  obtain ⟨A,hA,_⟩ := DiskIsotopy.exists_trail a
  refine ⟨g,A,?_⟩
  rw [diskElement,hA]
  rfl

def ofDisk (x : FramedLifts.Γ p) : SphereClasses p :=
  classOf p (endpoint p (liftDisk p x).choose_spec.choose)

theorem ofDisk_eq (x : FramedLifts.Γ p) :
    ofDisk p x = identify p h y (framedSpherePush p h y x) := by
  rw [ofDisk,← identify_push p h y,(liftDisk p x).choose_spec.choose_spec]

def cutClass (A : LabeledCut p.length) : SphereClasses p :=
  ofDisk p (motionLift p A.motion)

theorem cutClass_eq (A : LabeledCut p.length) :
    cutClass p A = identify p h y (LabeledCut.turn p h y A) :=
  ofDisk_eq p h y _

def markClass (i : Fin p.length) : SphereClasses p :=
  ofDisk p (mark p i)

theorem markClass_eq (i : Fin p.length) :
    markClass p i = identify p h y (framedSpherePush p h y (mark p i)) :=
  ofDisk_eq p h y _

def classTurns : Set (SphereClasses p) :=
  {g | ∃ (f : framedHomeos p) (t : SphereClasses p),
    t ∈ Set.range (cutClass p) ∪ Set.range (markClass p) ∧
      classOf p f * t * (classOf p f)⁻¹ = g}

theorem classTurns_eq :
    classTurns p = Group.conjugatesOfSet
      (identify p h y '' aroundSet p (framedSpherePush p h y)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨f,t,ht,rfl⟩
    apply Group.conj_mem_conjugatesOfSet
    rcases ht with (⟨A,rfl⟩ | ⟨i,rfl⟩)
    · let B := LabeledCut.present p A
      rw [cutClass_eq p h y,B.turn_eq h y,map_mul,map_mul,map_inv]
      apply Group.conj_mem_conjugatesOfSet
      exact Group.subset_conjugatesOfSet ⟨_,⟨_,Or.inl ⟨B.x,rfl⟩,rfl⟩,rfl⟩
    · rw [markClass_eq p h y]
      exact Group.subset_conjugatesOfSet ⟨_,⟨_,Or.inr ⟨i,rfl⟩,rfl⟩,rfl⟩
  intro t ht
  obtain ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,hg⟩ := Group.mem_conjugatesOfSet_iff.mp ht
  obtain ⟨g,rfl⟩ := isConj_iff.mp hg
  obtain ⟨f,rfl⟩ := QuotientGroup.mk'_surjective (fixedHomeos p) g
  refine ⟨f,_,?_,rfl⟩
  rcases hx with (⟨u,rfl⟩ | ⟨i,rfl⟩)
  · refine Or.inl ⟨LabeledCut.test p u,?_⟩
    rw [cutClass_eq p h y,LabeledCut.turn,LabeledCut.push,MonoidHom.comp_apply,LabeledCut.test_lift]
  · exact Or.inr ⟨i,markClass_eq p h y i⟩

variable (r : ℕ)

abbrev classPowers := OrderedPowers.colored (classTurns p) r

theorem identify_powers :
    (relations p r (framedSpherePush p h y)).map (identify p h y).toMonoidHom =
      classPowers p r := by
  rw [relations,OrderedPowers.colored,
    Subgroup.map_normalClosure _ _ (identify p h y).surjective,classPowers,classTurns_eq p h y]
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    rw [map_pow]
    exact OrderedPowers.relation _ r (Group.subset_conjugatesOfSet ⟨t,ht,rfl⟩)
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨_,⟨x,hx,rfl⟩,hg⟩ := Group.mem_conjugatesOfSet_iff.mp ht
  apply Subgroup.conjugatesOfSet_subset_normalClosure
  refine Group.mem_conjugatesOfSet_iff.mpr ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,?_⟩
  rw [map_pow]
  exact hg.pow r

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion
end
