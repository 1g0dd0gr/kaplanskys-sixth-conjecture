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

public import LeanK6.InvariantTensors.TensorOrbits.Model
public import Mathlib.RingTheory.Flat.TorsionFree

/-! # Torsion freeness on the product of the group and the orbit scheme -/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors.Orbit.Split
open scoped TensorProduct

variable {O A B : Type*} [CommRing O] [CommRing A] [CommRing B]
    [IsDomain O] [IsDiscreteValuationRing O] [Algebra O A] [Algebra O B]

theorem flat_of_injective [IsDomain A] (hA : Function.Injective (algebraMap O A)) :
    Module.Flat O A := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,← Submodule.isTorsionFree_iff_torsion_eq_bot]
  exact Module.isTorsionFree_iff_algebraMap_injective.mpr hA

theorem tensor_torsion_free [IsDomain A] [IsDomain B]
    (hA : Function.Injective (algebraMap O A)) (hB : Function.Injective (algebraMap O B)) :
    Module.IsTorsionFree O (A ⊗[O] B) := by
  have := flat_of_injective hA
  have := flat_of_injective hB
  infer_instance

omit [IsDiscreteValuationRing O] in
theorem away_injective [Module.IsTorsionFree O A] {π : O} (hπ : π ≠ 0) :
    Function.Injective (algebraMap A (Localization.Away (algebraMap O A π))) := by
  apply IsLocalization.injective _ (M := Submonoid.powers (algebraMap O A π))
  intro a ha
  obtain ⟨n,rfl⟩ := ha
  change algebraMap O A π ^ n ∈ nonZeroDivisors A
  rw [← map_pow,mem_nonZeroDivisors_iff_left]
  intro x hx
  rw [← Algebra.smul_def] at hx
  exact (smul_eq_zero_iff_right (pow_ne_zero n hπ)).mp hx

variable {I J : Type*} [Fintype I] (d : I → ℕ) (s t : J → List I)
    {K : Type*} [Field K] (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K]
    (a : Coefficient d s t → K)

abbrev productRing := Coord d R ⊗[R] model d s t R a

/-- Both factors embed into domains over the base. Over a DVR this
makes each flat. Their tensor product is therefore torsion-free. -/
theorem product_torsion_free : Module.IsTorsionFree R (productRing d s t R a) := by
  have hG := domain d R
  have hZ := model_domain d s t R a
  exact tensor_torsion_free (inc_injective d R) (model_injective d s t R a)

end LeanK6.IntegralTensors.Orbit.Split
