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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.OnStalks

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace ClosedCover

variable {P Q L U V W : Scheme.{0}} {I : Type}

def LocallyEqual (f g : P ⟶ Q) : Prop :=
  ∀ x : P, ∃ (Z : Scheme.{0}) (a : Z ⟶ P), x ∈ Set.range a ∧ a ≫ f = a ≫ g

theorem LocallyEqual.under {f g : P ⟶ Q} (h : LocallyEqual f g) (i : U ⟶ P) :
    LocallyEqual (i ≫ f) (i ≫ g) := by
  intro x
  obtain ⟨Z,a,⟨z,k⟩,e⟩ := h (i x)
  obtain ⟨y,l,_⟩ := Scheme.Pullback.exists_preimage_pullback x z k.symm
  refine ⟨_,pullback.fst i a,⟨y,l⟩,?_⟩
  rw [← Category.assoc,pullback.condition,Category.assoc,e,← Category.assoc,← pullback.condition,
    Category.assoc]

theorem LocallyEqual.cancel {f g : P ⟶ Q} (i : Q ⟶ V) [Mono i]
    (h : LocallyEqual (f ≫ i) (g ≫ i)) : LocallyEqual f g := by
  intro x
  obtain ⟨Z,a,u,e⟩ := h x
  exact ⟨Z,a,u,(cancel_mono i).mp (by rw [Category.assoc,e,Category.assoc])⟩

theorem LocallyEqual.equal [AlgebraicGeometry.IsReduced P] [Q.IsSeparated] {f g : P ⟶ Q}
    (h : LocallyEqual f g) : f = g := by
  have : Surjective (equalizer.ι f g) := by
    constructor
    intro x
    obtain ⟨Z,a,⟨z,rfl⟩,e⟩ := h x
    exact ⟨equalizer.lift a e z,by rw [← Scheme.Hom.comp_apply,equalizer.lift_ι]⟩
  exact ext_of_isDominant (equalizer.ι f g) (equalizer.condition f g)

theorem LocallyEqual.point {f g : P ⟶ Q} (h : LocallyEqual f g) (x : P) : f x = g x := by
  obtain ⟨Z,a,⟨z,rfl⟩,e⟩ := h x
  exact congrArg (fun k : Z ⟶ Q => k z) e

theorem LocallyEqual.ext [AlgebraicGeometry.IsReduced P] {f g : P ⟶ Q}
    (h : LocallyEqual f g) : f = g := by
  apply Scheme.hom_ext_of_forall
  intro x
  obtain ⟨V,u,v,_⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (f x))
  let W : P.Opens := f ⁻¹ᵁ V ⊓ g ⁻¹ᵁ V
  have l : Set.range (W.ι ≫ f) ⊆ Set.range V.ι := by
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨_,y.property.1⟩,rfl⟩
  have r : Set.range (W.ι ≫ g) ⊆ Set.range V.ι := by
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨_,y.property.2⟩,rfl⟩
  have : AlgebraicGeometry.IsReduced W.toScheme := isReduced_of_isOpenImmersion W.ι
  have : IsAffine V.toScheme := u
  refine ⟨W,⟨v,show g x ∈ V by rwa [← h.point]⟩,?_⟩
  have m : IsOpenImmersion.lift V.ι _ l = IsOpenImmersion.lift V.ι _ r :=
    LocallyEqual.equal (LocallyEqual.cancel V.ι (by
      rw [IsOpenImmersion.lift_fac,IsOpenImmersion.lift_fac]
      exact h.under _))
  rw [← IsOpenImmersion.lift_fac V.ι _ l,m,IsOpenImmersion.lift_fac]

end ClosedCover

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
