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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Point
public import LeanK6.Moduli.Stacks.DisjointUnions.Atlas

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory LeanK6.Divisibility.Algebraic.Affine
set_option synthInstance.maxSize 7000

universe u v

namespace SumPoints

open Orbifold

variable {ι : Type} (P : ι → Presentation) {X : Space.{u,v}} (c : ∀ i, Chart (P i) X)

abbrev atlas : Orbifold.Atlas := Coproduct.atlas (fun i => (P i).atlas)

abbrev inclusion (i : ι) : (P i).Obj ⥤ (atlas P).Obj :=
  (Coproduct.inclusion (fun j => (P j).atlas) i).base

def points : (atlas P).Obj ⥤ X.fiber ℂ :=
  CategoryTheory.Sigma.desc (C := fun i => (P i).Obj) (fun i => (c i).points)

theorem restrict (i : ι) : inclusion P i ⋙ points P c = (c i).points := rfl

theorem obj (i : ι) (x : (P i).Obj) :
    (points P c).obj ((inclusion P i).obj x) = (c i).points.obj x := rfl

theorem map (i : ι) {x y : (P i).Obj} (f : x ⟶ y) :
    (points P c).map ((inclusion P i).map f) = (c i).points.map f := rfl

abbrev Separated : Prop :=
  ∀ i j (x : (P i).U.C) (y : (P j).U.C), ((c i).atlas.obj x ⟶ (c j).atlas.obj y) → i = j

abbrev Onto : Prop :=
  ∀ x : X.fiber ℂ, ∃ i, ∃ y : (P i).U.C, Nonempty ((c i).atlas.obj y ⟶ x)

theorem faithful : (points P c).Faithful where
  map_injective := by
    intro x y f g h
    cases f with
    | @mk i x y f =>
      cases g with
      | mk g =>
        have e : f = g := (c i).fullyFaithful.map_injective h
        exact congrArg (CategoryTheory.Sigma.SigmaHom.mk (C := fun j => (P j).Obj) (i := i)) e

theorem full (disjoint : Separated P c) : (points P c).Full where
  map_surjective := by
    rintro ⟨i,x⟩ ⟨j,y⟩ f
    obtain rfl := disjoint i j ((P i).point x) ((P j).point y) f
    exact ⟨(inclusion P i).map ((c i).fullyFaithful.preimage (X := x) (Y := y) f),
      (c i).fullyFaithful.map_preimage (X := x) (Y := y) f⟩

def fullyFaithful (disjoint : Separated P c) : (points P c).FullyFaithful :=
  letI := faithful P c
  letI := full P c disjoint
  CategoryTheory.Functor.FullyFaithful.ofFullyFaithful _

theorem essential (surj : Onto P c) : (points P c).EssSurj := by
  constructor
  intro x
  obtain ⟨i,y,⟨f⟩⟩ := surj x
  exact ⟨(inclusion P i).obj ((P i).point.symm y),⟨asIso f⟩⟩

theorem isEquivalence (disjoint : Separated P c) (surj : Onto P c) :
    (points P c).IsEquivalence :=
  ⟨faithful P c,full P c disjoint,essential P c surj⟩

def equivalence (disjoint : Separated P c) (surj : Onto P c) :
    (atlas P).Obj ≌ X.fiber ℂ :=
  letI := isEquivalence P c disjoint surj
  (points P c).asEquivalence

theorem full_iff : (points P c).Full ↔ Separated P c := by
  refine ⟨?_,full P c⟩
  intro h i j x y f
  obtain ⟨g,_⟩ := (points P c).map_surjective
    (X := (inclusion P i).obj ((P i).point.symm x))
    (Y := (inclusion P j).obj ((P j).point.symm y)) f
  cases g
  rfl

theorem essential_iff : (points P c).EssSurj ↔ Onto P c := by
  refine ⟨?_,essential P c⟩
  rintro ⟨h⟩ x
  obtain ⟨⟨i,y⟩,⟨f⟩⟩ := h x
  exact ⟨i,(P i).point y,⟨f.hom⟩⟩

theorem isEquivalence_iff : (points P c).IsEquivalence ↔ Separated P c ∧ Onto P c :=
  ⟨fun h => ⟨(full_iff P c).mp h.full,(essential_iff P c).mp h.essSurj⟩,
    fun h => isEquivalence P c h.1 h.2⟩

def homEquiv (disjoint : Separated P c) (x y : (atlas P).Obj) :
    (x ⟶ y) ≃ ((points P c).obj x ⟶ (points P c).obj y) :=
  (fullyFaithful P c disjoint).homEquiv

def inertiaEquiv (disjoint : Separated P c) (x : (atlas P).Obj) :
    (x ⟶ x) ≃* ((points P c).obj x ⟶ (points P c).obj x) :=
  MulEquiv.ofBijective ((points P c).mapVertexGroup x) (homEquiv P c disjoint x x).bijective

def autEquiv (disjoint : Separated P c) (x : (atlas P).Obj) :
    Aut x ≃* Aut ((points P c).obj x) :=
  (fullyFaithful P c disjoint).autMulEquivOfFullyFaithful x

theorem homEquiv_apply (disjoint : Separated P c) {x y : (atlas P).Obj} (f : x ⟶ y) :
    homEquiv P c disjoint x y f = (points P c).map f := rfl

theorem inertiaEquiv_apply (disjoint : Separated P c) {x : (atlas P).Obj} (f : x ⟶ x) :
    inertiaEquiv P c disjoint x f = (points P c).map f := rfl

theorem autEquiv_apply (disjoint : Separated P c) {x : (atlas P).Obj} (f : Aut x) :
    autEquiv P c disjoint x f = (points P c).mapAut x f := rfl

theorem equivalence_functor (disjoint : Separated P c) (surj : Onto P c) :
    (equivalence P c disjoint surj).functor = points P c := rfl

theorem equivalence_restrict (disjoint : Separated P c) (surj : Onto P c) (i : ι) :
    inclusion P i ⋙ (equivalence P c disjoint surj).functor = (c i).points := rfl

def inertiaAt (disjoint : Separated P c) (surj : Onto P c) (x : X.fiber ℂ) :
    (x ⟶ x) ≃* ((equivalence P c disjoint surj).inverse.obj x ⟶
      (equivalence P c disjoint surj).inverse.obj x) :=
  let F := (equivalence P c disjoint surj).inverse
  MulEquiv.ofBijective (F.mapVertexGroup x)
    ((CategoryTheory.Functor.FullyFaithful.ofFullyFaithful F).map_bijective x x)

def autAt (disjoint : Separated P c) (surj : Onto P c) (x : X.fiber ℂ) :
    Aut x ≃* Aut ((equivalence P c disjoint surj).inverse.obj x) :=
  (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
    (equivalence P c disjoint surj).inverse).autMulEquivOfFullyFaithful x

end SumPoints

end LeanK6.Divisibility.Algebraic.Fibered
end
