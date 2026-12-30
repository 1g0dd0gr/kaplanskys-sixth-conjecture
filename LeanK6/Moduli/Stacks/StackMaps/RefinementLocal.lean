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

public import LeanK6.Moduli.Stacks.StackMaps.Transformation
public import LeanK6.Moduli.Stacks.Orbifolds.Refinement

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

def Map.HasLocalSections (F : Map A B) : Prop :=
  ∀ x : B.Obj, ∃ U : Set B.Obj, x ∈ U ∧ IsOpen U ∧ SimplyConnectedSpace U ∧
    ∃ s : C(U,A.Obj), ∀ y, F.base.obj (s y) = y.val

def Map.InducedArrows (F : Map A B) : Prop :=
  ∀ {T : Type} [TopologicalSpace T] (g : T → Orbifold.Arrow A.Obj),
    Continuous (fun t => (g t).src) → Continuous (fun t => (g t).tgt) →
    Continuous (fun t => F.onArrow (g t)) → Continuous g

structure LocalRefinement (A B : Orbifold.Atlas) where
  proj : Map A B
  [full : proj.base.Full]
  [faithful : proj.base.Faithful]
  sections : proj.HasLocalSections
  continuous_family : proj.InducedArrows

attribute [instance] LocalRefinement.full LocalRefinement.faithful

namespace LocalRefinement

variable (R : LocalRefinement A B) {i j l x y z : B.Obj}

def U (i : B.Obj) := (R.sections i).choose

theorem mem (i : B.Obj) : i ∈ R.U i := (R.sections i).choose_spec.1

theorem op (i : B.Obj) : IsOpen (R.U i) := (R.sections i).choose_spec.2.1

theorem simple (i : B.Obj) : SimplyConnectedSpace (R.U i) :=
  (R.sections i).choose_spec.2.2.1

def lift (i : B.Obj) : C(R.U i,A.Obj) := (R.sections i).choose_spec.2.2.2.choose

theorem above (h : x ∈ R.U i) : R.proj.base.obj (R.lift i ⟨x,h⟩) = x :=
  (R.sections i).choose_spec.2.2.2.choose_spec ⟨x,h⟩

def liftArrow (h : x ∈ R.U i) (k : y ∈ R.U j) (f : x ⟶ y) :
    R.lift i ⟨x,h⟩ ⟶ R.lift j ⟨y,k⟩ :=
  R.proj.base.preimage (eqToHom (R.above h) ≫ f ≫ eqToHom (R.above k).symm)

theorem proj_liftArrow (h : x ∈ R.U i) (k : y ∈ R.U j) (f : x ⟶ y) :
    R.proj.base.map (R.liftArrow h k f) =
      eqToHom (R.above h) ≫ f ≫ eqToHom (R.above k).symm :=
  R.proj.base.map_preimage _

theorem lift_id (h : x ∈ R.U i) : R.liftArrow h h (𝟙 x) = 𝟙 _ := by
  apply R.proj.base.map_injective
  rw [R.proj_liftArrow,R.proj.base.map_id,Category.id_comp,eqToHom_trans,eqToHom_refl]

theorem lift_comp (h : x ∈ R.U i) (k : y ∈ R.U j) (r : z ∈ R.U l)
    (f : x ⟶ y) (g : y ⟶ z) :
    R.liftArrow h r (f ≫ g) = R.liftArrow h k f ≫ R.liftArrow k r g := by
  apply R.proj.base.map_injective
  simp only [R.proj.base.map_comp,R.proj_liftArrow,Category.assoc,eqToHom_trans_assoc,
    eqToHom_refl,Category.id_comp]

theorem cast_arrow {x' y' : B.Obj} (hx : x' = x) (hy : y' = y) (g : x ⟶ y) :
    (⟨x',y',eqToHom hx ≫ g ≫ eqToHom hy.symm⟩ : Orbifold.Arrow B.Obj) = ⟨x,y,g⟩ := by
  subst x' y'
  simp

theorem on_liftArrow (h : x ∈ R.U i) (k : y ∈ R.U j) (f : x ⟶ y) :
    R.proj.onArrow ⟨_,_,R.liftArrow h k f⟩ = ⟨x,y,f⟩ := by
  rw [Map.onArrow,R.proj_liftArrow]
  exact cast_arrow (R.above h) (R.above k) f

theorem lift_continuous (i j : B.Obj) :
    Continuous (fun t : {a : Orbifold.Arrow B.Obj // a.src ∈ R.U i ∧ a.tgt ∈ R.U j} =>
      (⟨_,_,R.liftArrow t.property.1 t.property.2 t.val.hom⟩ : Orbifold.Arrow A.Obj)) := by
  apply R.continuous_family
  · exact (R.lift i).continuous.comp ((B.source.comp continuous_subtypeVal).subtype_mk _)
  · exact (R.lift j).continuous.comp ((B.target.comp continuous_subtypeVal).subtype_mk _)
  · simp only [R.on_liftArrow]
    exact continuous_subtypeVal

def localMap : LocalMap B A where
  U := R.U
  mem := R.mem
  op := R.op
  simple := R.simple
  obj := R.lift
  arrow := R.liftArrow
  unit := R.lift_id
  comp := R.lift_comp
  continuous := R.lift_continuous

end LocalRefinement

end LeanK6.Divisibility.Orbifold.Atlas
end
