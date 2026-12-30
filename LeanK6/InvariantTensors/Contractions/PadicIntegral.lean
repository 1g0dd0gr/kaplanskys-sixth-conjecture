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

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Algebra.Polynomial.Eval.Subring
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Integrality of elements of a p-adic field with norm at most one

We use Mathlib's spectral norm on the algebraic closure. The coefficients of the monic
minimal polynomial lie in the base valuation ring. This works before completing the
algebraic closure.
-/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors
open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- In any subextension, tested through a fixed embedding. -/
theorem integral_of_embedding_norm_le_one {L : Type*} [Field L]
    [Algebra (PadicInt p) L] [Algebra (Padic p) L] [IsScalarTower (PadicInt p) (Padic p) L]
    (ι : L →ₐ[(Padic p)] PadicAlgCl p) (x : L) (hx : ‖ι x‖ ≤ 1) :
    _root_.IsIntegral (PadicInt p) x := by
  let P := minpoly (Padic p) (ι x)
  have hm : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hc := (spectralValue_le_one_iff hm).mp hx
  have hmem : P ∈ (mapRingHom (algebraMap (PadicInt p) (Padic p))).range := by
    apply (mem_map_range _).mpr
    intro i
    exact ⟨⟨P.coeff i, hc i⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := hmem
  change Q.map (algebraMap (PadicInt p) (Padic p)) = P at hQ
  have hinj : Function.Injective (algebraMap (PadicInt p) (Padic p)) := IsFractionRing.injective _ _
  refine ⟨Q, Polynomial.monic_of_injective hinj (hQ.symm ▸ hm), ?_⟩
  rw [← Polynomial.aeval_def, Polynomial.aeval_eq_aeval_map (IsScalarTower.algebraMap_eq (PadicInt p) (Padic p) L).symm,
    hQ]
  apply ι.injective
  change ι (aeval x P) = ι 0
  rw [map_zero, ← Polynomial.aeval_algHom_apply ι x P]
  exact minpoly.aeval _ _

end LeanK6.IntegralTensors

