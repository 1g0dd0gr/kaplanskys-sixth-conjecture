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
public import LeanK6.TensorNorms.SimultaneousBounds.SimultaneousNorms
public import LeanK6.Divisibility.TraceEstimates.DimensionBound

@[expose] public section
namespace LeanK6.Divisibility
open LeanK6.PeriodMaps.Sphere.Geo LeanK6.TraceBounds

variable {K H V : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [Ring H] [HopfAlgebra K H] [FiniteDimensional K H] [IsSemisimpleRing H]
  [AddCommGroup V] [Module H V] [Module K V] [IsScalarTower K H V] [IsSimpleModule H V]

/-- Theorem 7.3 with the arithmetic criterion restricted to constituent local systems on
the smooth models of Proposition 4.6. -/
theorem of_sphere_criterion (arithmetic : OnDoubles OnSphere) :
    Module.finrank K V ∣ Module.finrank K H := by
  have spectrum : OnDoubles UnitSpectrum := @proposition_4_6 arithmetic
  -- Lemmas 5.1–5.4. Both contractions and a choice of bases are needed.
  have links := Argument.links spectrum
  have contractions := Argument.contractions links
  have norms : Stage.CostInput := @Argument.norms contractions Argument.bases
  -- Application of Lemmas 6.1 and 6.2 and Proposition 7.1 to Lemma 7.2.
  have partialTraces : PartialTraceEstimate := @Argument.partial_traces Argument.products (@proposition_7_1)
  -- Theorem 7.3. Compare exponents for each prime, then apply Lemma 2.1.
  have bounds := Argument.primes norms partialTraces
  have split := split_degree bounds
  exact Statements.lemma_2_1 (theorem_7_3_qbar split)

/-- Theorem 7.3 under the integrality criterion for finite local monodromy at infinity. -/
theorem divisibility_of_finite_boundary_integrality (criterion : FiniteBoundaryIntegrality) :
    Module.finrank K V ∣ Module.finrank K H :=
  of_sphere_criterion (sphere_criterion_of_boundary_integrality criterion)

end LeanK6.Divisibility
