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

public import LeanK6.Rigidity.Cohomology.Truncate
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Pass the unshifted truncation maps to the derived category.
Nonnegative cochain complexes are extended by zero in negative degrees.
-/

noncomputable section
open CategoryTheory CategoryTheory.Abelian HomologicalComplex

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

universe u v w
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 70000
set_option synthInstance.maxSize 1500
set_option maxRecDepth 4500

section Localize

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

abbrev derivedObject (K : CochainComplex C ℕ) : DerivedCategory C :=
  DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)

def derivedIso {K L : CochainComplex C ℕ} (f : K ⟶ L) [QuasiIso f] :
    derivedObject K ≅ derivedObject L :=
  asIso (DerivedCategory.Q.map (extendMap f ComplexShape.embeddingUpNat))

def derivedSingle (M : C) :
    (DerivedCategory.singleFunctor C 0).obj M ≅
      derivedObject ((CochainComplex.single₀ C).obj M) :=
  DerivedCategory.Q.mapIso (extendSingleIso ComplexShape.embeddingUpNat M 0 0 rfl).symm

/-- The two quasi-isomorphisms in the Deligne construction induce an isomorphism in
Mathlib's derived category. -/
def truncatedIso {M : C} {L : CochainComplex C ℕ}
    (f : (CochainComplex.single₀ C).obj M ⟶ L) (c : ℕ)
    (h : QuasiIso (HomologicalComplex.ιTruncLE ((CochainComplex.single₀ C).obj M) (below c)))
    (hf : QuasiIso (truncLEMap f (below c))) :
    (DerivedCategory.singleFunctor C 0).obj M ≅ derivedObject (HomologicalComplex.truncLE L (below c)) :=
  derivedSingle M ≪≫
    (derivedIso (HomologicalComplex.ιTruncLE ((CochainComplex.single₀ C).obj M) (below c))).symm ≪≫
    derivedIso (truncLEMap f (below c))

end Localize

variable {Y : Type u} [TopologicalSpace Y] [HasDerivedCategory.{w} (Sh Y)]

/-- Degree-one hypercohomology, written as morphisms from the constant
integer sheaf to the first shift of a derived object. -/
abbrev HyperFirst (K : DerivedCategory (Sh Y)) :=
  ShiftedHom ((DerivedCategory.singleFunctor (Sh Y) 0).obj (ZSheaf Y)) K (1 : ℤ)

theorem hyper_single (M : Sh Y) (v : Subsingleton (First M)) :
    Subsingleton (HyperFirst ((DerivedCategory.singleFunctor (Sh Y) 0).obj M)) := by
  let e : First M ≃ HyperFirst ((DerivedCategory.singleFunctor (Sh Y) 0).obj M) :=
    Ext.homEquiv
  exact ⟨fun a b => e.symm.injective (@Subsingleton.elim _ v _ _)⟩

theorem hyper_of_iso {K L : DerivedCategory (Sh Y)} (e : K ≅ L)
    (v : Subsingleton (HyperFirst L)) : Subsingleton (HyperFirst K) := by
  constructor
  intro a b
  apply (cancel_mono ((shiftFunctor (DerivedCategory (Sh Y)) (1 : ℤ)).map e.hom)).mp
  exact @Subsingleton.elim _ v _ _

end LeanK6.PeriodMaps.Sphere.Geo.Derived
