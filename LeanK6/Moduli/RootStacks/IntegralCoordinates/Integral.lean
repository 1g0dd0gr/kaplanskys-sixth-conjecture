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

public import LeanK6.Moduli.RootStacks.IntegralCoordinates.Total
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra.Normalization
open Polynomial
open scoped Classical

variable {R ι : Type} [CommRing R] (I : ι → Ideal R)

abbrev Pieces := ∀ i, R ⧸ I i

def includePieces : Pieces I →+* Total I :=
  RingHom.pi fun i =>
    (algebraMap (R ⧸ I i) (FractionRing (R ⧸ I i))).comp
      (Pi.evalRingHom (fun j => R ⧸ I j) i)

theorem includePieces_apply (a : Pieces I) (i : ι) :
    includePieces I a i = algebraMap (R ⧸ I i) _ (a i) := rfl

theorem includes : Function.Injective (includePieces I) := by
  intro a b h
  funext i
  exact IsFractionRing.injective (R ⧸ I i) (FractionRing (R ⧸ I i)) (congrFun h i)

theorem lift_exists (b : Base I) (i : ι) :
    ∃ c : R ⧸ I i, algebraMap (R ⧸ I i) (FractionRing (R ⧸ I i)) c = b.val i := by
  obtain ⟨r,hr⟩ := b.property
  exact ⟨Ideal.Quotient.mk (I i) r,congrFun hr i⟩

def project (i : ι) : Base I →+* (R ⧸ I i) where
  toFun b := (lift_exists I b i).choose
  map_zero' := by
    apply IsFractionRing.injective _ (FractionRing (R ⧸ I i))
    rw [(lift_exists I 0 i).choose_spec,map_zero]
    rfl
  map_one' := by
    apply IsFractionRing.injective _ (FractionRing (R ⧸ I i))
    rw [(lift_exists I 1 i).choose_spec,map_one]
    rfl
  map_add' b c := by
    apply IsFractionRing.injective _ (FractionRing (R ⧸ I i))
    rw [map_add,(lift_exists I (b+c) i).choose_spec,(lift_exists I b i).choose_spec,
      (lift_exists I c i).choose_spec]
    rfl
  map_mul' b c := by
    apply IsFractionRing.injective _ (FractionRing (R ⧸ I i))
    rw [map_mul,(lift_exists I (b*c) i).choose_spec,(lift_exists I b i).choose_spec,
      (lift_exists I c i).choose_spec]
    rfl

theorem integral_coordinate (i : ι) {z : Total I} (hz : IsIntegral (Base I) z) :
    IsIntegral (R ⧸ I i) (z i) := by
  refine IsIntegral.map_of_comp_eq (project I i)
    (Pi.evalRingHom (fun j => FractionRing (R ⧸ I j)) i) ?_ hz
  exact RingHom.ext fun b => (lift_exists I b i).choose_spec

theorem integral_lift (normal : ∀ i, IsIntegrallyClosed (R ⧸ I i))
    {z : Total I} (hz : IsIntegral (Base I) z) :
    ∃ a, includePieces I a = z := by
  have h (i : ι) : ∃ c : R ⧸ I i, algebraMap (R ⧸ I i) (FractionRing (R ⧸ I i)) c = z i :=
    (normal i).isIntegral_iff.mp (integral_coordinate I i hz)
  choose a ha using h
  exact ⟨a, funext ha⟩

theorem integral_pieces [Fintype ι] (a : Pieces I) :
    IsIntegral (Base I) (includePieces I a) := by
  choose u hu using fun i => Ideal.Quotient.mk_surjective (a i)
  let b := fun i => (toTotal I).rangeRestrict (u i)
  refine ⟨_, monic_prod_X_sub_C b Finset.univ, ?_⟩
  rw [← aeval_def,map_prod]
  funext i
  rw [Finset.prod_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [map_sub,aeval_X,aeval_C,Pi.sub_apply]
  apply sub_eq_zero.mpr
  change includePieces I a i = toTotal I (u i) i
  rw [includePieces_apply,toTotal_apply,hu]

theorem integral_iff [Fintype ι] (normal : ∀ i, IsIntegrallyClosed (R ⧸ I i)) (z : Total I) :
    IsIntegral (Base I) z ↔ ∃ a, includePieces I a = z := by
  refine ⟨integral_lift I normal, ?_⟩
  rintro ⟨a,rfl⟩
  exact integral_pieces I a

end LeanK6.Divisibility.RootAlgebra.Normalization
end
