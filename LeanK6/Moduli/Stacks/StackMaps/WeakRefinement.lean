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

public import LeanK6.Moduli.Stacks.StackMaps.WeakRefinementUnit
public import LeanK6.Moduli.Stacks.StackMaps.WeakRefinementAlgebraic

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

namespace WeakRefinement

variable (R : WeakRefinement A B) [LocallyPathConnectedSpace B.Obj]

def equivalence : A.Orb ≌ B.Orb where
  functor := R.proj.induced
  inverse := R.inverse
  unitIso := R.unitIso
  counitIso := R.counitIso
  functor_unitIso_comp p := by
    let x := A.point p
    let h := R.mem (R.proj.base.obj x)
    change R.proj.induced.map (A.jump (R.upArrow h)) ≫ B.jump (R.link h) = 𝟙 _
    rw [R.proj.map_jump,R.proj_upArrow,← B.jump_comp,IsIso.inv_hom_id,B.jump_id]
    rfl

theorem projection_equivalence : R.proj.induced.IsEquivalence :=
  inferInstanceAs R.equivalence.functor.IsEquivalence

def homEquiv (p q : A.Orb) : (p ⟶ q) ≃ (R.proj.induced.obj p ⟶ R.proj.induced.obj q) :=
  R.equivalence.fullyFaithfulFunctor.homEquiv

theorem homEquiv_apply (p q : A.Orb) (g : p ⟶ q) :
    R.homEquiv p q g = R.proj.induced.map g := rfl

end WeakRefinement

namespace Map

variable (F : Map A B)

theorem weakSections_of_germs
    (small : ∀ x : B.Obj, ∀ V ∈ 𝓝 x,
      ∃ U : Set B.Obj, x ∈ U ∧ IsOpen U ∧ SimplyConnectedSpace U ∧ U ⊆ V)
    (sections : ∀ x : B.Obj, ∃ V ∈ 𝓝 x, ∃ s : C(↥V,A.Obj),
      ∃ g : ∀ y : V, F.base.obj (s y) ⟶ y.val,
        Continuous (fun y => (⟨_,_,g y⟩ : Orbifold.Arrow B.Obj))) :
    F.HasWeakSections := by
  intro x
  obtain ⟨V,m,s,g,cg⟩ := sections x
  obtain ⟨U,h,op,t,sub⟩ := small x V m
  have ci : Continuous (Set.inclusion sub) := (IsEmbedding.inclusion sub).continuous
  exact ⟨U,h,op,t,⟨s ∘ Set.inclusion sub,s.continuous.comp ci⟩,
    fun y => g (Set.inclusion sub y),cg.comp ci⟩

variable [F.base.Full] [F.base.Faithful] [LocallyPathConnectedSpace B.Obj] [B.ContinuousOps]

theorem isEquivalence_of_weakSections (sections : F.HasWeakSections) (top : F.InducedArrows) :
    F.induced.IsEquivalence :=
  (show WeakRefinement A B from
    {proj := F,sections := sections,continuous_family := top,ops := inferInstance}).projection_equivalence

end Map

end LeanK6.Divisibility.Orbifold.Atlas
end
