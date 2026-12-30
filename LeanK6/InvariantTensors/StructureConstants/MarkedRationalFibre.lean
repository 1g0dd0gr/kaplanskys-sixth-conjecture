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
public import LeanK6.InvariantTensors.StructureConstants.MarkedGeometricDimensions
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.Localization.BaseChange
/-!
The rational generic fibre is obtained by inverting the nonzero elements of the orbit
model inside the universal gauge. Its fraction field agrees with that of the universal
gauge.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit LeanK6.Closure Split
open scoped TensorProduct nonZeroDivisors
variable {S k : Type} [Fintype S] [DecidableEq S] [Field k] (D : Shape S) (F : Rules S)
local instance rationalCoordDomain : IsDomain (Coord F.n k) := domain F.n k
local instance rationalModelDomain (w : D.Entry F → k) : IsDomain (model F.n D.src D.tgt k w) :=
  model_domain F.n D.src D.tgt k w

abbrev orbitDenoms (w : D.Entry F → k) : Submonoid (Coord F.n k) :=
  Algebra.algebraMapSubmonoid (Coord F.n k) (model F.n D.src D.tgt k w)⁰

theorem orbitDenoms_regular (w : D.Entry F → k) : D.orbitDenoms F w ≤ (Coord F.n k)⁰ := by
  rintro _ ⟨a,ha,rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun h => (mem_nonZeroDivisors_iff_ne_zero.mp ha) (Subtype.ext h))

abbrev orbitRationalFibre (w : D.Entry F → k) :=
  overTensorRing (model F.n D.src D.tgt k w) (FractionRing (model F.n D.src D.tgt k w)) (Coord F.n k)

def baseLocalEquiv (A G : Type) [CommRing A] [CommRing G] [Algebra A G] :
    overTensorRing A (FractionRing A) G ≃ₐ[FractionRing A] Localization (Algebra.algebraMapSubmonoid G A⁰) :=
  Localization.tensorRightAlgEquiv A⁰ G

def orbitRationalLocalization (w : D.Entry F → k) :
    D.orbitRationalFibre F w ≃ₐ[FractionRing (model F.n D.src D.tgt k w)] Localization (D.orbitDenoms F w) :=
  baseLocalEquiv _ _

def orbitRationalToFrac (w : D.Entry F → k) : D.orbitRationalFibre F w →+* FractionRing (Coord F.n k) :=
  (Localization.mapToFractionRing (FractionRing (Coord F.n k)) (D.orbitDenoms F w)
    (Localization (D.orbitDenoms F w)) (D.orbitDenoms_regular F w)).toRingHom.comp
      (D.orbitRationalLocalization F w).toRingEquiv.toRingHom

private abbrev overRightAlgebra (A E G : Type) [CommRing A] [CommRing E] [CommRing G]
    [Algebra A E] [Algebra A G] : Algebra G (overTensorRing A E G) := Algebra.TensorProduct.rightAlgebra

theorem orbitRationalToFrac_group (w : D.Entry F → k) (g : Coord F.n k) :
    D.orbitRationalToFrac F w (actualPureTensor _ _ _ 1 g) = algebraMap _ (FractionRing (Coord F.n k)) g := by
  let A := model F.n D.src D.tgt k w
  let G := Coord F.n k
  let K := FractionRing A
  let M := D.orbitDenoms F w
  let p := Localization.mapToFractionRing (FractionRing G) M (Localization M) (D.orbitDenoms_regular F w)
  have he : D.orbitRationalLocalization F w (actualPureTensor A K G 1 g) =
      algebraMap G (Localization M) g := Localization.tensorRightAlgEquiv_apply_one_tmul A⁰ g
  exact (congrArg p he).trans (p.commutes g)

private theorem loc_right (A G : Type) [CommRing A] [CommRing G] [Algebra A G] :
    letI := overRightAlgebra A (FractionRing A) G
    IsLocalization (Algebra.algebraMapSubmonoid G A⁰) (overTensorRing A (FractionRing A) G) := by
  letI := overRightAlgebra A (FractionRing A) G
  exact IsLocalization.tensorRight (R := A) (S := G) (A := FractionRing A) A⁰

private theorem actualFraction (G B L : Type) [CommRing G] [CommRing B] [CommRing L]
    [Algebra G B] [Algebra G L] [IsFractionRing G L] (M : Submonoid G) [IsLocalization M B]
    (f : B →+* L) (hf : ∀ g, f (algebraMap G B g) = algebraMap G L g) (hM : M ≤ G⁰) :
    letI := f.toAlgebra
    IsFractionRing B L := by
  letI := f.toAlgebra
  letI : IsScalarTower G B L := IsScalarTower.of_algebraMap_eq (fun g => (hf g).symm)
  exact IsFractionRing.isFractionRing_of_isLocalization M B L hM

theorem orbitRational_has_actual_fractionField (w : D.Entry F → k) :
    letI := (D.orbitRationalToFrac F w).toAlgebra
    IsFractionRing (D.orbitRationalFibre F w) (FractionRing (Coord F.n k)) := by
  let A := model F.n D.src D.tgt k w
  let G := Coord F.n k
  let B := D.orbitRationalFibre F w
  let L := FractionRing G
  letI : Algebra G B := overRightAlgebra A (FractionRing A) G
  letI : IsLocalization (D.orbitDenoms F w) B := loc_right A G
  exact actualFraction G B L (D.orbitDenoms F w) (D.orbitRationalToFrac F w)
    (D.orbitRationalToFrac_group F w) (D.orbitDenoms_regular F w)

end LeanK6.Structure.Shape
