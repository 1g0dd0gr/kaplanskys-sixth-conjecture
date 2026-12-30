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

public import LeanK6.Moduli.Stacks.StackMaps.RefinementUnit
public import Mathlib.Topology.IsLocalHomeomorph

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Orbifold.Atlas
open Set Filter Topology
open CategoryTheory ChartMaps LeanK6.PeriodMaps.Atlas
set_option synthInstance.maxSize 7000

variable {A B : Orbifold.Atlas}

namespace LocalRefinement

variable (R : LocalRefinement A B) [LocallyPathConnectedSpace B.Obj]

def equivalence : A.Orb ≌ B.Orb where
  functor := R.proj.induced
  inverse := R.inverse
  unitIso := R.unitIso
  counitIso := R.counitIso
  functor_unitIso_comp p := by
    let x := A.point p
    let h := R.mem (R.proj.base.obj x)
    change R.proj.induced.map (A.jump (R.upArrow h)) ≫ B.jump (eqToHom (R.above h)) = 𝟙 _
    rw [R.proj.map_jump,R.proj_upArrow,← B.jump_comp,eqToHom_trans,eqToHom_refl,B.jump_id]
    rfl

theorem projection_equivalence : R.proj.induced.IsEquivalence :=
  inferInstanceAs R.equivalence.functor.IsEquivalence

def homEquiv (p q : A.Orb) : (p ⟶ q) ≃ (R.proj.induced.obj p ⟶ R.proj.induced.obj q) :=
  R.equivalence.fullyFaithfulFunctor.homEquiv

theorem homEquiv_apply (p q : A.Orb) (g : p ⟶ q) :
    R.homEquiv p q g = R.proj.induced.map g := rfl

end LocalRefinement

namespace Map

variable (F : Map A B)

theorem sections_of_localHomeomorph (onto : Function.Surjective F.base.obj)
    (etale : IsLocalHomeomorph F.base.obj)
    (small : ∀ x : B.Obj, ∀ V ∈ 𝓝 x,
      ∃ U : Set B.Obj, x ∈ U ∧ IsOpen U ∧ SimplyConnectedSpace U ∧ U ⊆ V) :
    F.HasLocalSections := by
  intro y
  obtain ⟨x,rfl⟩ := onto y
  obtain ⟨e,mem,eq⟩ := etale x
  have h : F.base.obj x ∈ e.target := by rw [eq]; exact e.map_source mem
  obtain ⟨U,m,op,s,sub⟩ := small _ _ (e.open_target.mem_nhds h)
  refine ⟨U,m,op,s,⟨fun t => e.symm t.val,?_⟩,?_⟩
  · exact e.continuousOn_symm.comp_continuous continuous_subtypeVal (fun t => sub t.property)
  · intro t
    exact (congrFun eq _).trans (e.right_inv (sub t.property))

variable [F.base.Full] [F.base.Faithful] [LocallyPathConnectedSpace B.Obj]

theorem isEquivalence_of_localSections (sections : F.HasLocalSections) (top : F.InducedArrows) :
    F.induced.IsEquivalence :=
  (show LocalRefinement A B from
    {proj := F,sections := sections,continuous_family := top}).projection_equivalence

theorem isEquivalence_of_localHomeomorph (onto : Function.Surjective F.base.obj)
    (etale : IsLocalHomeomorph F.base.obj)
    (small : ∀ x : B.Obj, ∀ V ∈ 𝓝 x,
      ∃ U : Set B.Obj, x ∈ U ∧ IsOpen U ∧ SimplyConnectedSpace U ∧ U ⊆ V)
    (top : F.InducedArrows) : F.induced.IsEquivalence :=
  F.isEquivalence_of_localSections (F.sections_of_localHomeomorph onto etale small) top

end Map
end LeanK6.Divisibility.Orbifold.Atlas
end
