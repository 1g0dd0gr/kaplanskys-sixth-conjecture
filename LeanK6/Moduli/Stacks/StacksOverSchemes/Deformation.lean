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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.SmoothProperStacks

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v

open LeanK6.Divisibility.Algebraic.Affine Formal

variable {X : Space.{u,v}} {P : Presentation} {x : X.fiber ℂ}

structure Deformation (x : X.fiber ℂ) where
  obj : X.fiber (DualNumber ℂ)
  base : (X.pull π).obj obj ⟶ x

namespace Deformation

def relation (x : X.fiber ℂ) : Setoid (Deformation x) where
  r a b := ∃ f : a.obj ⟶ b.obj, (X.pull π).map f ≫ b.base = a.base
  iseqv := {
    refl a := ⟨𝟙 _,by rw [CategoryTheory.Functor.map_id,Category.id_comp]⟩
    symm := by
      rintro a b ⟨f,h⟩
      exact ⟨inv f,by rw [CategoryTheory.Functor.map_inv,← h,IsIso.inv_hom_id_assoc]⟩
    trans := by
      rintro a b d ⟨f,h⟩ ⟨g,k⟩
      exact ⟨f ≫ g,by rw [CategoryTheory.Functor.map_comp,Category.assoc,k,h]⟩ }

abbrev Classes (x : X.fiber ℂ) := Quotient (relation x)

def classOf (a : Deformation x) : Classes x := Quotient.mk (relation x) a

theorem eq_iff (a b : Deformation x) :
    a.classOf = b.classOf ↔ ∃ f : a.obj ⟶ b.obj, (X.pull π).map f ≫ b.base = a.base :=
  Quotient.eq

end Deformation

abbrev Infinitesimal {U : Affine} (u : U.C) :=
  {z : U.Pt (DualNumber ℂ) // push π z = u}

namespace Chart

variable (a : Chart P X) {u : P.U.C} (e : a.atlas.obj u ⟶ x)

def deform (z : Infinitesimal u) : Deformation.Classes x :=
  Deformation.classOf (X := X)
    ⟨a.atlas.obj z.val,a.atlas.along π z.val u z.property ≫ e⟩

theorem deform_injective : Function.Injective (a.deform e) := by
  intro z w eq
  obtain ⟨f,h⟩ := (Deformation.eq_iff _ _).mp eq
  change (X.pull π).map f ≫ a.atlas.along π w.val u w.property ≫ e =
    a.atlas.along π z.val u z.property ≫ e at h
  rw [← Category.assoc,cancel_mono] at h
  change a.atlas.obj z.val ⟶ a.atlas.obj w.val at f
  have k : push π (a.encode f) = P.e.app u := by
    rw [a.push_encode π f z.property w.property,h,IsIso.inv_hom_id,a.encode_id]
  have hs := P.source.formallyEtale P.arrows P.objects
  have lift := P.s.existsUnique_lift hs π surjective nilpotent
    (P.e.app u) z.val (z.property.trans ((P.laws ℂ).se u).symm)
  have r : a.encode f = P.e.app z.val :=
    lift.unique ⟨a.s f,k⟩ ⟨(P.laws _).se _,by rw [P.e.push_app,z.property]⟩
  exact Subtype.ext (((a.t f).symm.trans ((congrArg P.t.app r).trans ((P.laws _).te _))).symm)

theorem lift_deformation (d : Deformation x) (z : P.U.Pt (DualNumber ℂ))
    (φ : a.atlas.obj z ⟶ d.obj) : ∃ w, a.deform e w = d.classOf := by
  let F := X.pull π
  let b := a.atlas.along π z (push π z) rfl
  let u₀ := inv b ≫ F.map φ ≫ d.base ≫ inv e
  obtain ⟨r,⟨hs,hr⟩,_⟩ := P.s.existsUnique_lift (P.source.formallyEtale P.arrows P.objects)
    π surjective nilpotent (a.encode u₀) z (a.s u₀).symm
  have h : push π (P.t.app r) = u := by rw [P.t.push_app,hr,a.t]
  let w : Infinitesimal u := ⟨P.t.app r,h⟩
  let ψ : a.atlas.obj z ⟶ a.atlas.obj w.val := a.decode r hs rfl
  let c := a.atlas.along π w.val u w.property
  have he : inv b ≫ F.map ψ ≫ c = u₀ := by
    apply a.encode_injective
    exact (a.push_encode π ψ rfl w.property).symm.trans
      ((congrArg (push π) (a.encode_decode r hs rfl)).trans hr)
  have hv : F.map ψ ≫ c = F.map φ ≫ d.base ≫ inv e :=
    (cancel_epi (inv b)).mp he
  refine ⟨w,(Deformation.eq_iff _ _).mpr ⟨inv ψ ≫ φ,?_⟩⟩
  change F.map (inv ψ ≫ φ) ≫ d.base = c ≫ e
  rw [F.map_comp,F.map_inv,Category.assoc]
  apply (cancel_epi (F.map ψ)).mp
  rw [IsIso.hom_inv_id_assoc,← Category.assoc,hv,Category.assoc,Category.assoc,
    IsIso.inv_hom_id,Category.comp_id]

end Chart


end LeanK6.Divisibility.Algebraic.Fibered
end
