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

public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-! A finite-order scalar in the local field comes from the fixed
algebraic closure of the rationals, with exactly the same power relation. -/
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open Polynomial

theorem framing_value {k K : Type*} [Field k] [IsAlgClosed k] [Field K]
    (σ : k →+* K) (θ : K) (r : ℕ) (hr : 0 < r) (hθ : θ ^ r = 1) :
    ∃ t : k, t ^ r = 1 ∧ σ t = θ := by
  let P : Polynomial k := X ^ r - C 1
  have hP : P ≠ 0 := (monic_X_pow_sub_C (1 : k) hr.ne').ne_zero
  have hz : θ ∈ (P.map σ).roots := by
    apply (mem_roots ((Polynomial.map_ne_zero_iff σ.injective).mpr hP)).mpr
    simp [Polynomial.IsRoot, P, hθ]
  rw [← roots_map_of_injective_of_card_eq_natDegree σ.injective
    IsAlgClosed.card_roots_eq_natDegree] at hz
  obtain ⟨t, _, he⟩ := Multiset.mem_map.mp hz
  refine ⟨t, σ.injective ?_, he⟩
  rw [map_pow, map_one, he, hθ]

end LeanK6.ColoredSpheres.Braid.RibbonOperators
