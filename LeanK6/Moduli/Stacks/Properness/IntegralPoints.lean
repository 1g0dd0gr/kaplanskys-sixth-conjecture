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

public import LeanK6.Moduli.Stacks.Properness.Criterion

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Algebraic
open MvPolynomial

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B] {X Y : Affine}

def Affine.push (φ : A →ₐ[ℂ] B) (x : X.Pt A) : X.Pt B :=
  ⟨fun i => φ (x.val i),fun j =>
    (comp_aeval_apply x.val φ (X.eqn j)).symm.trans ((congrArg φ (x.property j)).trans (map_zero φ))⟩

theorem Affine.push_injective {φ : A →ₐ[ℂ] B} (h : Function.Injective φ) :
    Function.Injective (Affine.push (X := X) φ) := by
  intro x y e
  exact Subtype.ext (funext fun i => h (congrArg (fun p : X.Pt B => p.val i) e))

theorem Affine.push_image {φ : A →ₐ[ℂ] B} (h : Function.Injective φ) (y : X.Pt B) :
    (∃ x : X.Pt A, Affine.push φ x = y) ↔ ∀ i, y.val i ∈ Set.range φ := by
  classical
  refine ⟨?_,?_⟩
  · rintro ⟨x,rfl⟩ i
    exact ⟨x.val i,rfl⟩
  · intro hy
    choose v e using hy
    have hv : v ∈ X.locus A := by
      intro j
      apply h
      rw [comp_aeval_apply,map_zero,show (fun i => φ (v i)) = y.val from funext e]
      exact y.property j
    exact ⟨⟨v,hv⟩,Subtype.ext (funext e)⟩

theorem Regular.push_app (f : Regular X Y) (φ : A →ₐ[ℂ] B) (x : X.Pt A) :
    Affine.push φ (f.app x) = f.app (Affine.push φ x) :=
  Subtype.ext (funext fun i => comp_aeval_apply x.val φ (f.pol i))

variable {K : Type} [Field K] [Algebra ℂ K]

@[instance_reducible] def integralAlgebra (O : ValuationSubring K) (h : ∀ c, algebraMap ℂ K c ∈ O) : Algebra ℂ O :=
  ((algebraMap ℂ K).codRestrict O h).toAlgebra

theorem integralTower (O : ValuationSubring K) (h : ∀ c, algebraMap ℂ K c ∈ O) :
    let := integralAlgebra O h
    IsScalarTower ℂ O K :=
  let := integralAlgebra O h
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable (O : ValuationSubring K) [Algebra ℂ O] [IsScalarTower ℂ O K]

theorem integral_constants (c : ℂ) : algebraMap ℂ K c ∈ O := by
  rw [IsScalarTower.algebraMap_apply ℂ O K]
  exact (algebraMap ℂ O c).property

abbrev Affine.generic (x : X.Pt O) : X.Pt K := push (IsScalarTower.toAlgHom ℂ O K) x

theorem Affine.generic_injective : Function.Injective (Affine.generic (X := X) O) :=
  push_injective (φ := IsScalarTower.toAlgHom ℂ O K) fun _ _ h => Subtype.ext h

theorem Affine.generic_iff (x : X.Pt K) :
    (∃ y : X.Pt O, Affine.generic O y = x) ↔ ∀ i, x.val i ∈ O := by
  constructor
  · rintro ⟨y,rfl⟩ i
    exact (y.val i).property
  · intro h
    exact (Affine.push_image (φ := IsScalarTower.toAlgHom ℂ O K)
      (fun _ _ e => Subtype.ext e) x).mpr (fun i => ⟨⟨x.val i,h i⟩,rfl⟩)

theorem Regular.generic_app (f : Regular X Y) (x : X.Pt O) :
    Affine.generic O (f.app x) = f.app (Affine.generic O x) :=
  f.push_app _ _

variable {U R : Affine} (s t : Regular R U)

def ExtensionAtClosedFields : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℂ L] [IsAlgClosed L] (P : ValuationSubring L)
    [Algebra ℂ P] [IsScalarTower ℂ P L] (x : U.Pt L),
    ∃ y : U.Pt P, ∃ r : R.Pt L, s.app r = x ∧ t.app r = Affine.generic P y

def UniqueDiagonalExtension : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℂ L] (P : ValuationSubring L)
    [Algebra ℂ P] [IsScalarTower ℂ P L] (x y : U.Pt P)
    (r : R.Pt L), s.app r = Affine.generic P x → t.app r = Affine.generic P y →
    ∃! d : R.Pt P, s.app d = x ∧ t.app d = y ∧ Affine.generic P d = r

theorem valuative_iff_extension : Valuative s t ↔ ExtensionAtClosedFields s t := by
  constructor
  · intro v L _ _ _ P _ _ x
    obtain ⟨r,a,b⟩ := v L P (integral_constants P) x
    obtain ⟨y,hy⟩ := (Affine.generic_iff P _).mpr b
    exact ⟨y,r,a,hy.symm⟩
  · intro h L _ _ _ P hP x
    let := integralAlgebra P hP
    let := integralTower P hP
    obtain ⟨y,r,a,b⟩ := h L P x
    exact ⟨r,a,(Affine.generic_iff P _).mp ⟨y,b.symm⟩⟩

variable {s t}

theorem UniqueDiagonalExtension.valuative (h : UniqueDiagonalExtension s t) :
    ValuativeDiagonal s t := by
  intro L _ _ _ P hP r a b
  let := integralAlgebra P hP
  let := integralTower P hP
  obtain ⟨x,hx⟩ := (Affine.generic_iff P _).mpr a
  obtain ⟨y,hy⟩ := (Affine.generic_iff P _).mpr b
  obtain ⟨d,⟨_,_,e⟩,_⟩ := h L P x y r hx.symm hy.symm
  exact (Affine.generic_iff P _).mp ⟨d,e⟩

end LeanK6.Divisibility.Algebraic
end
