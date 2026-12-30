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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.RawPoints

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

variable {A B D : SchemeOver}

namespace ProjectiveLine

open Data.Moving

variable {R S : Type} [CommRing R] [CommRing S]

abbrev line (X : Site) : SchemeOver :=
  FamilyOf.curve (X:=X) (show 2 ≤ 2 from le_rfl) (standard X.unop)

abbrev proj (X : Site) : line X ⟶ space X :=
  FamilyOf.π (X:=X) le_rfl (standard X.unop)

def ofPair (f : Y ⟶ X) : PLine Y.unop ↪ Models.At (proj X) f :=
  (coordinate (imageOf (standard X.unop) f)).symm.toEmbedding.trans
    (FamilyOf.realize le_rfl (standard X.unop) f)

theorem ofPair_pull (f : Y ⟶ X) (w : PLine Y.unop) (g : Z ⟶ Y) :
    (ofPair f w).pull g = ofPair (g ≫ f) (PLine.map g.unop.hom.toRingHom w) := by
  let d := standard X.unop
  change (FamilyOf.realize le_rfl d f ((coordinate _).symm w)).pull g =
    FamilyOf.realize le_rfl d (g ≫ f) ((coordinate _).symm _)
  rw [FamilyOf.realize_pull]
  apply congrArg (FamilyOf.realize le_rfl d (g ≫ f))
  apply (coordinate (imageOf (imageOf d f) g)).injective
  rw [coordinate_map,Equiv.apply_symm_apply]
  exact (Equiv.apply_symm_apply _ _).symm

theorem represented (f : Y ⟶ X) (u : Models.At (proj X) f) :
    ∃ P : Sieve Y, P ∈ etaleTopology Y ∧
      ∀ {Z : Site} (g : Z ⟶ Y), P g → ∃ w : PLine Z.unop, u.pull g = ofPair (g ≫ f) w := by
  let d := standard X.unop
  obtain ⟨P,l,e⟩ := FamilyOf.locally le_rfl d f u
  refine ⟨P,l,?_⟩
  intro Z g h
  obtain ⟨p,t⟩ := e g h
  refine ⟨coordinate _ p,t.trans ?_⟩
  exact congrArg (FamilyOf.realize le_rfl d (g ≫ f)) (Equiv.symm_apply_apply _ _).symm

abbrev affine (X : Site) := relativeSpec X (Polynomial X.unop)

abbrev origin (X : Site) : affine X ⟶ X := structureArrow _ _

def polynomial (f : Y ⟶ X) : OverTest X (Polynomial X.unop) f ≃ Y.unop :=
  let := f.unop.hom.toRingHom.toAlgebra
  { toFun := fun g => g Polynomial.X
    invFun := fun y => Polynomial.aeval y
    left_inv := fun _ => Polynomial.algHom_ext (Polynomial.aeval_X _)
    right_inv := Polynomial.aeval_X }

def parameters (X Y : Site) :
    (Y ⟶ affine X) ≃ (Σ _ : Y ⟶ X, Y.unop) :=
  (testEquiv X (Polynomial X.unop)).trans (Equiv.sigmaCongrRight polynomial)

theorem parameters_origin (a : Y ⟶ affine X) : (parameters X Y a).1 = a ≫ origin X := rfl

theorem parameters_x (a : Y ⟶ affine X) :
    (parameters X Y a).2 = Window.asRing a (Polynomial.X : Polynomial X.unop) := rfl

theorem parameters_change (a : Y ⟶ affine X) (g : Z ⟶ Y) :
    parameters X Z (g ≫ a) = ⟨g ≫ (parameters X Y a).1,g.unop.hom (parameters X Y a).2⟩ :=
  Sigma.ext (Category.assoc _ _ _) (heq_of_eq rfl)

end ProjectiveLine

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
