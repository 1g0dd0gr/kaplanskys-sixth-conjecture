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

public import LeanK6.InvariantTensors.InvariantProjection.Lift
public import LeanK6.InvariantTensors.Contractions.Invariants

/-! # Excluding the invariant inverse on the schematic orbit closure (§5.3) -/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors.Orbit
open LeanK6.TracePairing LeanK6.GroundField MvPolynomial

variable {I J : Type*} [Finite I] [Fintype J] (d : I → ℕ) (s t : J → List I)
    (p : ℕ) [Fact p.Prime] (a : Coefficient d s t → PadicAlgCl p)

/-- The constant functions on the orbit which are represented by
polynomials over the valuation ring are integral. This applies to the
inverse of any uniformizer in a chosen field of definition. -/
theorem integral_constant (h : Diagrams d s t p a) (P : Ambient p (Coefficient d s t))
    (c : PadicAlgCl p) (hP : ∀ g, IsGauge d g → atTuple p (transformed d s t a g) P = c) :
    c ∈ integers p := by
  obtain ⟨m,Q,hm,hQ,he⟩ := scalarLift p d s t a P c hP
  have hv := invariants_of_contractions d s t p a h Q hQ
  rw [he] at hv
  rw [integral_iff,LeanK6.IntegralTensors.local_iff]
  by_cases hc : c = 0
  · exact Or.inl hc
  right
  have hn := hv.resolve_left (pow_ne_zero _ hc)
  rw [(finiteValue_normalized p).pow hc] at hn
  exact nonneg_of_mul_nonneg_right hn (Nat.cast_pos.mpr hm)

theorem inverse_prime_excluded (h : Diagrams d s t p a) :
    ∀ P : Ambient p (Coefficient d s t), ¬ ∀ g, IsGauge d g →
      atTuple p (transformed d s t a g) P = (p : PadicAlgCl p)⁻¹ :=
  exclude_inverse_prime d s t p a h (scalarLift p d s t a)

end LeanK6.IntegralTensors.Orbit
