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

public import LeanK6.InvariantTensors.Contractions.FFT

/-!
# From complete contractions to invariant values (§5.3)

The first statement gives integral coefficients for the multilinear
case. The second applies the same triangular system with the uniform
lower bound for the coefficients of the polarization of a power.
-/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors.Orbit
open LeanK6.GroundField LeanK6.TracePairing Permutation

variable {I J : Type*} [Finite I] (d : I → ℕ) (s t : J → List I)
    (p : ℕ) [Fact p.Prime]

/-- A nonzero invariant restriction with integral matrix entries
is an integral linear combination of the retained matchings. -/
theorem integral_multilinear {r : ℕ} (j : Fin r → J)
    (T : Slice d s t j → PadicAlgCl p) (hi : Invariant d s t j T) (hne : T ≠ 0)
    (hT : ∀ u, T u ∈ integers p) :
    ∃ (n : ℕ) (F : Frame n) (B : Placement d s t j F) (c : Fin n → integers p),
      B.reordered T = F.operator (fun i => (c i : PadicAlgCl p)) ∧
      ∀ a : Coefficient d s t → PadicAlgCl p,
        (∑ v, T v * copies d s t a j v) =
          ∑ i, B.contraction a i * (c i : PadicAlgCl p) := by
  obtain ⟨n, F, B, c, hc⟩ := (fft d s t p r j T hi).resolve_left hne
  have hb (b u : F.Word) : AtLeast (finiteValue p) 0 (F.operator c b u) := by
    rw [← hc, ← local_iff, ← integral_iff]
    exact hT (B.mixed (u,b))
  have hl := F.lower (finiteValue_normalized p) (finiteValue_nonarch p) c hb
  refine ⟨n, F, B, fun i => ⟨c i, ?_⟩, hc, fun a => B.evaluate a T c hc⟩
  exact (integral_iff p _).mpr ((local_iff p _).mpr (hl i))

variable [Fintype J] (a : Coefficient d s t → PadicAlgCl p)

/-- All polynomial invariant values are integral, provided every complete
contraction, with arbitrary repetitions, takes an integral value. -/
theorem invariants_of_contractions (h : Diagrams d s t p a) : InvariantValues d s t p a :=
  all_invariants d s t p a (fft d s t p) h

theorem exclude_inverse_prime (h : Diagrams d s t p a) (lift : ScalarLift p d s t a) :
    ∀ P : Ambient p (Coefficient d s t), ¬ ∀ g, IsGauge d g →
      atTuple p (transformed d s t a g) P = (p : PadicAlgCl p)⁻¹ :=
  values_exclude_constant d s t p a lift (invariants_of_contractions d s t p a h)

end LeanK6.IntegralTensors.Orbit
