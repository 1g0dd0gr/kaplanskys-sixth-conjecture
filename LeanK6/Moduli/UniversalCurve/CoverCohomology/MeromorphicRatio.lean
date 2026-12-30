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

public import LeanK6.Moduli.UniversalCurve.CoverCohomology.Cover
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.LocalProperties.Projective

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
open scoped Classical


open Polynomial

theorem overlap_projective (R U W : Type) [CommRing R] [CommRing U] [CommRing W]
    [Algebra R U] [Algebra R W] [Algebra R[X] U] [Algebra U W] [IsScalarTower R U W]
    [IsScalarTower R R[X] U] [Module.Projective R[X] U]
    [IsLocalization.Away (algebraMap R[X] U X) W] : Module.Projective R W := by
  let : IsScalarTower R R[X] (LaurentPolynomial R) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [Polynomial.algebraMap_eq, LaurentPolynomial.algebraMap_eq_toLaurent,
        Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap]
  let : Algebra R[X] W := ((algebraMap U W).comp (algebraMap R[X] U)).toAlgebra
  let : IsScalarTower R[X] U W := IsScalarTower.of_algebraMap_eq' rfl
  have hx : IsUnit (algebraMap R[X] W X) :=
    IsLocalization.Away.algebraMap_isUnit (algebraMap R[X] U X)
  have hu : ∀ a : Submonoid.powers (X : R[X]), IsUnit (algebraMap R[X] W a.val) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact hx.pow n
  let : Algebra (LaurentPolynomial R) W := (IsLocalization.lift hu).toAlgebra
  let : IsScalarTower R[X] (LaurentPolynomial R) W :=
    IsScalarTower.of_algebraMap_eq fun p => (IsLocalization.lift_eq hu p).symm
  let : IsScalarTower R (LaurentPolynomial R) W := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    rw [IsScalarTower.algebraMap_apply R R[X] (LaurentPolynomial R),
      ← IsScalarTower.algebraMap_apply R[X] (LaurentPolynomial R) W,
      IsScalarTower.algebraMap_apply R U W, IsScalarTower.algebraMap_apply R R[X] U]
    rfl
  have h := IsLocalizedModule.restrictScalars_powers (X : R[X]) (Algebra.linearMap U W)
  let : Module.Projective (LaurentPolynomial R) W :=
    Module.projective_of_isLocalizedModule (Submonoid.powers (X : R[X]))
      ((Algebra.linearMap U W).restrictScalars R[X])
  exact Module.Projective.trans R (LaurentPolynomial R) W

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
