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

public import LeanK6.InvariantTensors.Contractions.Generic
public import LeanK6.InvariantTensors.Contractions.FiberPoint
public import Mathlib.Algebra.Polynomial.Roots

/-! # Rational points in a nonempty open of the image -/
@[expose] public section
noncomputable section
namespace LeanK6.Closure
open LeanK6.IntegralTensors Polynomial

variable {k A D : Type*} [Field k] [IsAlgClosed k] [CommRing A] [CommRing D]
    [IsDomain A] [IsDomain D] [IsNoetherianRing A]

/-- A dense image contains a principal open, also on algebraically closed points. -/
theorem open_points (k : Type*) [Field k] [IsAlgClosed k]
    (f : A →+* D) (hf : Function.Injective f) (hft : f.FiniteType) :
    ∃ g : A, g ≠ 0 ∧ ∀ ρ : A →+* k, ρ g ≠ 0 → ∃ φ : D →+* k, φ.comp f = ρ := by
  obtain ⟨g,hg,ho⟩ := principal_open_in_image f hf
    (RingHom.FinitePresentation.of_finiteType.mp hft)
  refine ⟨g,hg,fun ρ hρ => ?_⟩
  obtain ⟨Q,hQ,he⟩ := ho (RingHom.ker ρ) (RingHom.ker_isPrime ρ) hρ
  obtain ⟨φ,hφ⟩ := point_above_prime f hft (RingHom.ker ρ) Q he
    (RingHom.kerLift ρ) (RingHom.kerLift_injective ρ) (RingHom.id k)
  exact ⟨φ,RingHom.ext fun a => hφ a⟩

/-- A regular function with finite image over each fibre is algebraic
over the subring defining the fibres. Otherwise the map together with
the function dominates an affine line over the base. -/
theorem algebraic_of_finite [Algebra A D] [Algebra.FiniteType A D]
    (x : D)
    (fib : ∀ z : A, z ≠ 0 → ∃ ρ : A →+* k, ρ z ≠ 0 ∧
      Set.Finite {v | ∃ ψ : D →+* k, ψ.comp (algebraMap A D) = ρ ∧ ψ x = v}) :
    IsAlgebraic A x := by
  by_contra ht
  let f : A[X] →+* D := (aeval x).toRingHom
  have hf : Function.Injective f := transcendental_iff_injective.mp ht
  have hmap : f.comp C = algebraMap A D :=
    RingHom.ext fun a => aeval_C x a
  have hft : f.FiniteType :=
    RingHom.FiniteType.of_comp_finiteType (f := C) (hmap.symm ▸
      RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType A D))
  obtain ⟨P,hP,ho⟩ := open_points k f hf hft
  obtain ⟨i,hi⟩ : ∃ i, P.coeff i ≠ 0 := by
    by_contra! h
    apply hP
    ext i
    exact (h i).trans (coeff_zero i).symm
  obtain ⟨ρ,hρ,hS⟩ := fib _ hi
  have hn : P.map ρ ≠ 0 := by
    intro h
    apply hρ
    rw [← coeff_map,h,coeff_zero]
  obtain ⟨v,hv,hout⟩ := ((eventually_eval_ne_zero_cofinite hn).and
    (show ∀ᶠ v in Filter.cofinite, v ∉ {v | ∃ ψ : D →+* k,
      ψ.comp (algebraMap A D) = ρ ∧ ψ x = v} from hS.compl_mem_cofinite)).exists
  rw [eval_map] at hv
  obtain ⟨ψ,hψ⟩ := ho (eval₂RingHom ρ v) hv
  apply hout
  refine ⟨ψ,?_,?_⟩
  · rw [← hmap,← RingHom.comp_assoc,hψ]
    exact RingHom.ext fun a => eval₂_C _ _
  · have hx := DFunLike.congr_fun hψ X
    rw [RingHom.comp_apply,show f X = x from aeval_X x] at hx
    exact hx.trans (eval₂_X _ _)

end LeanK6.Closure
