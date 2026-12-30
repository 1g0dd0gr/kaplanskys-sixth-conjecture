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

public import LeanK6.InvariantTensors.OrbitClosure.Extension
public import LeanK6.TensorNorms.ValuedFields.UltraAlgebraic
public import LeanK6.TensorNorms.ValuedFields.UltraPolynomial

/-! # Limits of a trivalent tuple stay in the original orbit (§5.4) -/
@[expose] public section
noncomputable section
namespace LeanK6.Closure
open LeanK6.IntegralTensors.Orbit LeanK6.Ultra Filter MvPolynomial

variable {I J K : Type*} [NormedField K] [IsAlgClosed K] [IsUltrametricDist K]
    [Fintype I] [Finite J] (d : I → ℕ) (s t : J → List I)
    (a : Coefficient d s t → K)

/-- The changes of trivalent bases can be unbounded. Only the coefficients
of the re-expressed structure are required to be bounded. -/
theorem limit_change_of_basis
    (h : ∀ y, OnClosure d s t a y → (relative d s t a y).Finite)
    (x : Coefficient d s t → bounded K)
    (hx : ∀ᶠ n in U, ∃ g, IsGauge d g ∧ transformed d s t a g = atIndex n ∘ x) :
    ∃ g, IsGauge d g ∧ transformed d s t (base K ∘ a) g = reduce K ∘ x := by
  apply orbit_extension d s t a h
  intro P hP
  apply reduce_zero x P
  filter_upwards [hx] with n hn
  obtain ⟨g,hg,he⟩ := hn
  rw [← he]
  exact hP g hg

end LeanK6.Closure
