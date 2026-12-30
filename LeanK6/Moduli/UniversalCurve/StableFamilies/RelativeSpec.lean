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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.Invariant
public import LeanK6.Moduli.UniversalCurve.StableFamilies.ProperModuli
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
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

variable (X : Site) (A : Type) [CommRing A] [Algebra X.unop A]

abbrev relativeSpec :=
  let := ((algebraMap X.unop A).comp (algebraMap ℂ X.unop)).toAlgebra
  spec A

def structureArrow : relativeSpec X A ⟶ X :=
  let := ((algebraMap X.unop A).comp (algebraMap ℂ X.unop)).toAlgebra
  (CommAlgCat.ofHom (show X.unop →ₐ[ℂ] A from
    { __ := algebraMap X.unop A, commutes' _ := rfl })).op

theorem map_flat (h : Module.Flat X.unop A) : AlgebraicGeometry.Flat (send (structureArrow X A)).left := by
  change AlgebraicGeometry.Flat (Spec.map (CommRingCat.ofHom (algebraMap X.unop A)))
  apply HasRingHomProperty.Spec_iff.mpr
  exact RingHom.flat_algebraMap_iff.mpr h

theorem map_finite_presentation (h : Algebra.FinitePresentation X.unop A) :
    LocallyOfFinitePresentation (send (structureArrow X A)).left := by
  change LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap X.unop A)))
  apply HasRingHomProperty.Spec_iff.mpr
  exact RingHom.finitePresentation_algebraMap.mpr h

abbrev OverTest (f : Y ⟶ X) :=
  let := f.unop.hom.toRingHom.toAlgebra
  A →ₐ[X.unop] Y.unop

def evaluate (f : Y ⟶ X) (w : OverTest X A f) : Y ⟶ relativeSpec X A :=
  let := ((algebraMap X.unop A).comp (algebraMap ℂ X.unop)).toAlgebra
  let := f.unop.hom.toRingHom.toAlgebra
  (CommAlgCat.ofHom (show A →ₐ[ℂ] Y.unop from
    { __ := w.toRingHom
      commutes' := fun c => (w.commutes (algebraMap ℂ X.unop c)).trans (f.unop.hom.commutes c) })).op

theorem evaluate_base (f : Y ⟶ X) (w : OverTest X A f) :
    evaluate X A f w ≫ structureArrow X A = f := by
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  let := f.unop.hom.toRingHom.toAlgebra
  exact AlgHom.ext w.commutes

def convert (g : Y ⟶ relativeSpec X A) :
    OverTest X A (g ≫ structureArrow X A) :=
  let := ((algebraMap X.unop A).comp (algebraMap ℂ X.unop)).toAlgebra
  let := (g ≫ structureArrow X A).unop.hom.toRingHom.toAlgebra
  show A →ₐ[X.unop] Y.unop from { __ := g.unop.hom.toRingHom, commutes' _ := rfl }

theorem evaluate_convert (g : Y ⟶ relativeSpec X A) :
    evaluate X A _ (convert X A g) = g := rfl

def forgetTest (f : Y ⟶ X) (w : OverTest X A f) : A →+* Y.unop :=
  let := f.unop.hom.toRingHom.toAlgebra
  w.toRingHom

theorem test_ext {f g : Y ⟶ X} (w : OverTest X A f) (z : OverTest X A g)
    (h : f = g) (e : forgetTest X A f w = forgetTest X A g z) : HEq w z := by
  subst g
  let := f.unop.hom.toRingHom.toAlgebra
  exact heq_of_eq (AlgHom.toRingHom_injective e)

def testEquiv :
    (Y ⟶ relativeSpec X A) ≃ (Σ f : Y ⟶ X, OverTest X A f) where
  toFun g := ⟨g ≫ structureArrow X A,convert X A g⟩
  invFun p := evaluate X A p.1 p.2
  left_inv g := evaluate_convert X A g
  right_inv := by
    rintro ⟨f,w⟩
    exact Sigma.ext (evaluate_base X A f w) (test_ext X A _ _ (evaluate_base X A f w) rfl)

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
