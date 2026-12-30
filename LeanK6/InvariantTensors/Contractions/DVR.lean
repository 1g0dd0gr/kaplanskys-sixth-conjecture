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

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! # The generic point of a DVR is the basic open of a uniformizer -/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors
open IsDiscreteValuationRing

variable {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K]

theorem away_uniformizer (π : O) (hπ : Irreducible π) : IsLocalization.Away π K := by
  have hi := IsFractionRing.injective O K
  have hπ' : algebraMap O K π ≠ 0 := (map_ne_zero_iff _ hi).mpr hπ.ne_zero
  apply IsLocalization.Away.mk π (isUnit_iff_ne_zero.mpr hπ') _ _
  · intro x
    obtain ⟨r,s,hs,rfl⟩ := IsFractionRing.div_surjective (A := O) x
    obtain ⟨n,u,hu⟩ := eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hs) hπ
    have hne : algebraMap O K s ≠ 0 := (map_ne_zero_iff _ hi).mpr (nonZeroDivisors.ne_zero hs)
    refine ⟨n,r * ↑u⁻¹,?_⟩
    rw [div_mul_eq_mul_div,div_eq_iff hne,← map_mul,hu]
    have he : r * ↑u⁻¹ * (u * π ^ n) = r * π ^ n := by
      rw [mul_assoc,← mul_assoc (↑u⁻¹ : O),Units.inv_mul,one_mul]
    rw [he,map_mul,map_pow]
  · exact fun a b h => ⟨0, by rw [hi h]⟩

theorem fraction_finite_type (O K : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] : Algebra.FiniteType O K := by
  obtain ⟨π,hπ⟩ := exists_irreducible O
  have hl : IsLocalization.Away π K := away_uniformizer π hπ
  have hf : Algebra.FinitePresentation O K := IsLocalization.Away.finitePresentation π
  infer_instance

theorem injective_of_uniformizer {D : Type*} [CommRing D] [IsDomain D]
    (f : O →+* D) (π : O) (hπ : Irreducible π) (hf : f π ≠ 0) :
    Function.Injective f := by
  refine (RingHom.injective_iff_ker_eq_bot f).mpr (eq_bot_iff.mpr ?_)
  intro x hx
  by_contra hn
  obtain ⟨n,u,hu⟩ := eq_unit_mul_pow_irreducible (show x ≠ 0 from hn) hπ
  change f x = 0 at hx
  rw [hu,map_mul,map_pow] at hx
  exact (mul_ne_zero (u.isUnit.map f).ne_zero (pow_ne_zero n hf)) hx

end LeanK6.IntegralTensors
