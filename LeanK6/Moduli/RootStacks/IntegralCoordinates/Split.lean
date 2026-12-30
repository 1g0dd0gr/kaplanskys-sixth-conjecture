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

public import LeanK6.Moduli.RootStacks.IntegralCoordinates.Integral
public import LeanK6.Moduli.RootStacks.IntegralCoordinates.Fractions

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra.Normalization
open Polynomial
open scoped Classical

variable {R ι : Type} [CommRing R] (I : ι → Ideal R)

theorem kernel : RingHom.ker (toTotal I) = iInf I := by
  ext a
  rw [RingHom.mem_ker,Ideal.mem_iInf]
  constructor
  · intro h i
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply IsFractionRing.injective _ (FractionRing (R ⧸ I i))
    rw [map_zero]
    exact congrFun h i
  intro h
  funext i
  rw [toTotal_apply,Ideal.Quotient.eq_zero_iff_mem.mpr (h i),map_zero]
  rfl

def boundary : (R ⧸ iInf I) ≃+* Base I :=
  (Ideal.quotEquivOfEq (kernel I).symm).trans (RingHom.quotientKerEquivRange (toTotal I))

theorem boundary_apply (a : R) : boundary I (Ideal.Quotient.mk _ a) = (toTotal I).rangeRestrict a := by
  rw [boundary,RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivRange,RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

abbrev Normalized := integralClosure (Base I) (FractionRing (Base I))

def restrict : R →+* Normalized I :=
  (algebraMap (Base I) (Normalized I)).comp
    ((boundary I).toRingHom.comp (Ideal.Quotient.mk _))

theorem restrict_apply (a : R) :
    (restrict I a).val = algebraMap (Base I) (FractionRing (Base I))
      ((toTotal I).rangeRestrict a) := by
  change algebraMap (Base I) (FractionRing (Base I))
    (boundary I (Ideal.Quotient.mk _ a)) = _
  rw [boundary_apply]

variable [Fintype ι]
variable (e : Total I ≃ₐ[Base I] FractionRing (Base I))

def normalize : Pieces I →+* Normalized I :=
  (e.toRingEquiv.toRingHom.comp (includePieces I)).codRestrict (Normalized I) fun a =>
    (mem_integralClosure_iff _ _).mpr ((isIntegral_algEquiv e).mpr (integral_pieces I a))

theorem normalize_apply (a : Pieces I) : (normalize I e a).val = e (includePieces I a) := rfl

theorem bijective (normal : ∀ i, IsIntegrallyClosed (R ⧸ I i)) :
    Function.Bijective (normalize I e) := by
  constructor
  · intro a b h
    exact includes I (e.injective (congrArg Subtype.val h))
  intro z
  obtain ⟨w, hw⟩ := e.surjective z.val
  have hz : IsIntegral (Base I) (e w) := by
    rw [hw]
    exact (mem_integralClosure_iff _ _).mp z.property
  obtain ⟨a,ha⟩ := (integral_iff I normal w).mp ((isIntegral_algEquiv e).mp hz)
  exact ⟨a,Subtype.ext ((congrArg e ha).trans hw)⟩

variable (x : ι → R) (zero : ∀ i, x i ∈ I i)
  (sep : ∀ i j, i ≠ j → Ideal.Quotient.mk (I i) (x j) ∈ nonZeroDivisors (R ⧸ I i))
  (normal : ∀ i, IsIntegrallyClosed (R ⧸ I i))

def fractions : Total I ≃ₐ[Base I] FractionRing (Base I) := by
  letI := total_quotient I x zero sep
  exact IsLocalization.algEquiv (nonZeroDivisors (Base I)) _ _

def splitClosure : Normalized I ≃+* Pieces I :=
  (RingEquiv.ofBijective _ (bijective I (fractions I x zero sep) normal)).symm

theorem split_restrict (a : R) :
    splitClosure I x zero sep normal (restrict I a) = fun i => Ideal.Quotient.mk (I i) a := by
  symm
  apply (splitClosure I x zero sep normal).symm_apply_eq.mp
  apply Subtype.ext
  change (normalize I (fractions I x zero sep) (fun i => Ideal.Quotient.mk (I i) a)).val = _
  rw [normalize_apply,restrict_apply]
  exact (fractions I x zero sep).commutes ((toTotal I).rangeRestrict a)

end LeanK6.Divisibility.RootAlgebra.Normalization
end
