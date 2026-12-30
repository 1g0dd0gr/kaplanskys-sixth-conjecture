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

public import LeanK6.Moduli.UniversalCurve.Deformations.CompareFiberTensor
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootRatios.CompareFiber
open scoped Classical
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {S T U X Y Z : Scheme.{u}}

theorem iso_on_spec {R B D : CommRingCat.{u}} (q : Spec B ⟶ Spec R) (f : Spec D ⟶ Spec B)
    [hf : IsFinite f] [hp : Flat (f ≫ q)] [hq : LocallyOfFinitePresentation q]
    [hd : LocallyOfFinitePresentation (f ≫ q)] (h : Fields q f) : IsIso f := by
  obtain ⟨a,rfl⟩ := Spec.map_surjective q
  obtain ⟨b,rfl⟩ := Spec.map_surjective f
  let : Algebra R B := a.hom.toAlgebra
  let : Algebra B D := b.hom.toAlgebra
  let : Algebra R D := (a ≫ b).hom.toAlgebra
  let : IsScalarTower R B D := IsScalarTower.of_algebraMap_eq' rfl
  rw [← Spec.map_comp] at hp hd
  let : Module.Finite B D := (IsFinite.SpecMap_iff b).mp hf
  let : Module.Flat R D := Flat.SpecMap_iff.mp hp
  let : Algebra.FinitePresentation R B := (LocallyOfFinitePresentation.SpecMap_iff _).mp hq
  let : Algebra.FinitePresentation R D := (LocallyOfFinitePresentation.SpecMap_iff _).mp hd
  exact iso_spec_of_fields (R:=R) (B:=B) (D:=D) h

theorem iso_affine_target {R B : CommRingCat.{u}} (q : Spec B ⟶ Spec R) (f : X ⟶ Spec B)
    [IsFinite f] [Flat (f ≫ q)] [LocallyOfFinitePresentation q]
    [LocallyOfFinitePresentation (f ≫ q)] (h : Fields q f) : IsIso f := by
  have : IsAffine X := isAffine_of_isAffineHom f
  have k : Flat ((X.isoSpec.inv ≫ f) ≫ q) := by rw [Category.assoc]; infer_instance
  have l : LocallyOfFinitePresentation ((X.isoSpec.inv ≫ f) ≫ q) := by
    rw [Category.assoc]
    infer_instance
  exact ((MorphismProperty.isomorphisms Scheme).cancel_left_of_respectsIso X.isoSpec.inv f).mp
    (iso_on_spec q _ (h.source X.isoSpec.inv))

end LeanK6.Divisibility.RootRatios.CompareFiber
end
