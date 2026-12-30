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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Formula
public import LeanK6.Moduli.Stacks.StacksOverSchemes.DeformationEquiv
public import LeanK6.Moduli.Stacks.EtaleCharts.JetForm

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000

namespace LeanK6.Divisibility.Algebraic.Fibered.PositiveFormStack
open CategoryTheory Orbifold
open scoped CategoryTheory.Prod Classical

universe u v

theorem deform_arrow {X : Space.{u,v}} {P : Presentation} {x : X.fiber ℂ}
    (c : Chart P X) {y z : P.Obj} (a : y ⟶ z)
    (e : c.atlas.obj (P.point y) ⟶ x) (d : c.atlas.obj (P.point z) ⟶ x)
    (h : c.points.map a ≫ d = e) (p : Infinitesimal (P.point y)) (q : Infinitesimal (P.point z))
    (eq : c.deform e p = c.deform d q) :
    ∃ r : P.R.Pt (DualNumber ℂ), Affine.push Formal.π r = P.raw a ∧
      P.s.app r = p.val ∧ P.t.app r = q.val := by
  obtain ⟨f,hf⟩ := (Deformation.eq_iff _ _).mp eq
  change c.atlas.obj p.val ⟶ c.atlas.obj q.val at f
  let b := c.atlas.along Formal.π p.val (P.point y) p.property
  let g := c.atlas.along Formal.π q.val (P.point z) q.property
  change (X.pull Formal.π).map f ≫ g ≫ d = b ≫ e at hf
  have hs : inv b ≫ (X.pull Formal.π).map f ≫ g = c.points.map a := by
    apply (cancel_mono d).mp
    rw [Category.assoc,Category.assoc,hf,h,IsIso.inv_hom_id_assoc]
  refine ⟨c.encode f,?_,c.s f,c.t f⟩
  rw [c.push_encode Formal.π f p.property q.property,hs]
  exact c.encode_decode _ (P.raw_s a) (P.raw_t a)

theorem exchange_commutes {C : Type*} {D : Type*} [Category C] [Category D]
    (F : C ≌ D) {z : C} {x : D} (e : F.functor.obj z ⟶ x) :
    F.functor.map (F.unitIso.hom.app z ≫ F.inverse.map e) ≫ F.counitIso.hom.app x = e := by
  have h : F.functor.map (F.inverse.map e) ≫ F.counitIso.hom.app x =
      F.counitIso.hom.app (F.functor.obj z) ≫ e := F.counitIso.hom.naturality e
  rw [F.functor.map_comp,Category.assoc,h,← Category.assoc]
  exact (congrArg (fun r => r ≫ e) (F.functor_unitIso_comp z)).trans (Category.id_comp e)

variable (T : PositiveFormStack.{u,v})

def tangentCoordinates (x : T.points) : T.stack.Tangent x ≃ T.tangent x :=
  ((T.metric (T.liftIndex x)).jetEquiv (T.liftPoint x)).trans
    (T.toSmoothProperEtaleStack.deformationEquiv (T.liftIso x))

variable {E : LocalSystem T.Orb}

def evalJet (η : T.OneForm E) (x : T.points) (u : T.tangent x) :
    E.fiber (T.stack.asVertex.obj x) :=
  (η (T.liftIndex x)).val ((T.part (T.liftIndex x)).atlas.vertex (T.liftPoint x))
    ((T.tangentCoordinates x).symm u)

theorem evalJet_coordinates (η : T.OneForm E) (x : T.points) (v : T.stack.Tangent x) :
    T.evalJet η x (T.tangentCoordinates x v) =
      (η (T.liftIndex x)).val ((T.part (T.liftIndex x)).atlas.vertex (T.liftPoint x)) v := by
  rw [evalJet,Equiv.symm_apply_apply]

theorem jet_transport (η : T.OneForm E) {x : T.points}
    {z t : T.stack.dm.atlas.Obj} (a : z ⟶ t)
    (e : T.stack.evaluate.obj z ⟶ x) (d : T.stack.evaluate.obj t ⟶ x)
    (h : T.stack.evaluate.map a ≫ d = e) (v : (T.part z.1).V) (w : (T.part t.1).V)
    (eq : (T.rep z.1).chart.deform e ((T.metric z.1).jetEquiv z.2 v) =
      (T.rep t.1).chart.deform d ((T.metric t.1).jetEquiv t.2 w)) :
    (η t.1).val ((T.part t.1).atlas.vertex t.2) w =
      E.parallel (T.stack.dm.atlas.jump a)
        ((η z.1).val ((T.part z.1).atlas.vertex z.2) v) := by
  cases a with
  | @mk i y z a =>
    obtain ⟨r,hr,hs,ht⟩ := deform_arrow (T.rep i).chart a e d h
      ((T.metric i).jetEquiv y v) ((T.metric i).jetEquiv z w) eq
    have p := (T.metric i).jet_form
      (E := E.pull (T.stack.dm.includePart i)) (η i) a r hr hs ht
    let j := Coproduct.inclusion T.stack.dm.charts i
    let b := (T.part i).atlas.jump a
    change (η i).val ((T.part i).atlas.vertex y) v = E.T (j.induced.map b)
      ((η i).val ((T.part i).atlas.vertex z) w) at p
    have pb : j.induced.map b = T.stack.dm.atlas.jump (j.base.map a) := j.map_jump a
    rw [pb] at p
    exact ((congrArg (E.parallel (T.stack.dm.atlas.jump (j.base.map a))) p).trans
      (E.parallel_T _ _)).symm

theorem evalJet_deform (η : T.OneForm E) (x : T.points) (z : T.stack.dm.atlas.Obj)
    (e : T.stack.evaluate.obj z ⟶ x) (v : (T.part z.1).V) :
    T.evalJet η x ((T.rep z.1).chart.deform e ((T.metric z.1).jetEquiv z.2 v)) =
      E.parallel (T.stack.dm.atlas.jump (T.stack.equivalence.unitIso.hom.app z ≫
        T.stack.equivalence.inverse.map e))
        ((η z.1).val ((T.part z.1).atlas.vertex z.2) v) := by
  let u := (T.rep z.1).chart.deform e ((T.metric z.1).jetEquiv z.2 v)
  exact T.jet_transport η (z := z) (t := T.stack.equivalence.inverse.obj x)
    (T.stack.equivalence.unitIso.hom.app z ≫ T.stack.equivalence.inverse.map e)
    e (T.liftIso x) (exchange_commutes T.stack.equivalence e) v
    ((T.tangentCoordinates x).symm u) ((T.tangentCoordinates x).apply_symm_apply u).symm

theorem evalJet_exchange {A D : Stack.{u,v}} (f : Stack.Map A D T.stack)
    (η : T.OneForm E) (x : A.points) (d : D.points) :
    let z := Stack.value f (A.equivalence.inverse.obj x) (D.equivalence.inverse.obj d)
    ∀ v : (T.part z.1).V,
      T.evalJet η (Stack.stackValue f x d)
        ((T.rep z.1).chart.deform (Stack.identifies f x d) ((T.metric z.1).jetEquiv z.2 v)) =
      E.parallel (Stack.compareAt f x d)
        ((η z.1).val ((T.part z.1).atlas.vertex z.2) v) :=
  fun v => T.evalJet_deform η _ _ (Stack.identifies f x d) v

end LeanK6.Divisibility.Algebraic.Fibered.PositiveFormStack
end
