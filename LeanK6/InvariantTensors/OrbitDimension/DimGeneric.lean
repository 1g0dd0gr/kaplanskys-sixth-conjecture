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

public import LeanK6.InvariantTensors.IntegralOrbits.Dimension
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.FieldTheory.FinTrdeg

@[expose] public section
open LeanK6.Divisibility.OrbitClosure IsLocalRing
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
namespace LeanK6.Divisibility.OrbitClosure

open Algebra

theorem generically_algebraic {S D L : Type*} [CommRing S] [IsDomain S]
    [CommRing D] [IsDomain D] [Algebra S D] [Field L] [Algebra S L] [Algebra D L]
    [IsScalarTower S D L] [IsFractionRing D L]
    (m : Ideal D) [m.IsPrime] [Algebra.QuasiFiniteAt S m]
    (hi : Function.Injective (algebraMap S L)) : Algebra.IsAlgebraic S L := by
  have h₀ : Algebra.QuasiFiniteAt S (⊥ : Ideal D) :=
    Algebra.QuasiFiniteAt.of_le (bot_le : (⊥ : Ideal D) ≤ m)
  have hL : IsLocalization (⊥ : Ideal D).primeCompl L := by
    rw [Ideal.primeCompl_bot]
    exact ‹IsFractionRing D L›
  let e := IsLocalization.algEquiv (⊥ : Ideal D).primeCompl
    (Localization.AtPrime (⊥ : Ideal D)) L
  have hS : Algebra.QuasiFinite S L :=
    (Algebra.QuasiFinite.iff_of_algEquiv (e.restrictScalars S)).mp h₀
  let F := FractionRing S
  let f : F →+* L := IsFractionRing.lift hi
  let _ := f.toAlgebra
  have hSF : IsScalarTower S F L :=
    IsScalarTower.of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap hi r).symm
  have hF := Algebra.QuasiFinite.of_restrictScalars S F L
  have hfin : Module.Finite F L := Module.Finite.of_quasiFinite
  have hf : Algebra.IsAlgebraic F L := .of_finite F L
  have ht : Algebra.IsAlgebraic S F := IsLocalization.isAlgebraic F (nonZeroDivisors S)
  exact Algebra.IsAlgebraic.trans S F L

theorem trdeg_polynomial {O L ι : Type*} [CommRing O] [IsDomain O] [Field L]
    [Algebra O L] [Algebra (MvPolynomial ι O) L] [IsScalarTower O (MvPolynomial ι O) L]
    [Finite ι] (hi : Function.Injective (algebraMap (MvPolynomial ι O) L))
    [Algebra.IsAlgebraic (MvPolynomial ι O) L] :
    trdeg O L = Nat.card ι := by
  have hf := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  let _ := Fintype.ofFinite ι
  have h := lift_trdeg_add_eq O (MvPolynomial ι O) L
  rw [trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic (MvPolynomial ι O) L),
    MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype] at h
  simpa [Nat.card_eq_fintype_card] using h.symm

theorem trdeg_base (O K L : Type*) [CommRing O] [IsDomain O] [Field K] [Field L]
    [Algebra O K] [IsFractionRing O K] [Algebra O L] [Algebra K L] [IsScalarTower O K L] :
    trdeg K L = trdeg O L := by
  have hk : Algebra.IsAlgebraic O K := IsLocalization.isAlgebraic K (nonZeroDivisors O)
  have h := lift_trdeg_add_eq O K L
  rw [trdeg_eq_zero_iff.mpr hk] at h
  simpa using h

end LeanK6.Divisibility.OrbitClosure
