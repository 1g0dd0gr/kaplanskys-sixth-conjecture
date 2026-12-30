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

public import LeanK6.InvariantTensors.Contractions.Parameters
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet

/-!
# A closed special point and a generic orbit point on a common curve

The morphism from the group to the orbit closure is of finite type
and dominant. Chevalley's theorem gives a constructible image. The
basic constructible piece containing the generic point has no nonzero
equations, so it gives the required open subset of the image.
-/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors

open PrimeSpectrum

variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]

theorem principal_open_in_image (f : A →+* B) (hf : Function.Injective f)
    (hfp : f.FinitePresentation) :
    ∃ g : A, g ≠ 0 ∧ ∀ q : Ideal A, q.IsPrime → g ∉ q →
      ∃ Q : Ideal B, Q.IsPrime ∧ Q.comap f = q := by
  let η : PrimeSpectrum A := ⟨⊥, inferInstance⟩
  have hη : η ∈ Set.range (PrimeSpectrum.comap f) := by
    refine ⟨⟨⊥, inferInstance⟩, PrimeSpectrum.ext ?_⟩
    change Ideal.comap f ⊥ = ⊥
    rw [← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot f).mp hf
  obtain ⟨T, hT⟩ := exists_constructibleSetData_iff.mpr (isConstructible_range_comap hfp)
  rw [← hT, ConstructibleSetData.toSet] at hη
  obtain ⟨C, hC, hm⟩ := Set.mem_iUnion₂.mp hη
  change η ∈ zeroLocus (Set.range C.g) \ zeroLocus {C.f} at hm
  have hg : Set.range C.g ⊆ ((⊥ : Ideal A) : Set A) := hm.1
  have hne : C.f ≠ 0 := by
    intro h
    exact hm.2 (Set.singleton_subset_iff.mpr (Ideal.mem_bot.mpr h))
  refine ⟨C.f, hne, fun q hq hqf => ?_⟩
  let x : PrimeSpectrum A := ⟨q, hq⟩
  have hx : x ∈ Set.range (PrimeSpectrum.comap f) := by
    rw [← hT, ConstructibleSetData.toSet]
    refine Set.mem_iUnion₂.mpr ⟨C, hC, ?_⟩
    exact ⟨hg.trans (show (⊥ : Ideal A) ≤ q from bot_le),
      fun h => hqf (Set.singleton_subset_iff.mp h)⟩
  obtain ⟨Q, hQ⟩ := hx
  exact ⟨Q.asIdeal, Q.isPrime, congrArg PrimeSpectrum.asIdeal hQ⟩

/-- Choose a multiple of π in the prescribed open. The height and
dimension statements refer to the quotient local at m. -/
theorem curve_in_image [IsNoetherianRing A] (f : A →+* B)
    (hf : Function.Injective f) (hft : f.FiniteType)
    (m : Ideal A) [m.IsMaximal] (π : A) (hπ : π ≠ 0) (hπm : π ∈ m) :
    ∃ (q : Ideal A) (Q : Ideal B), q.IsPrime ∧ Q.IsPrime ∧ Q.comap f = q ∧
      q ≤ m ∧ π ∉ q ∧ (m.map (Ideal.Quotient.mk q)).height = 1 := by
  obtain ⟨g, hg, ho⟩ := principal_open_in_image f hf
    (RingHom.FinitePresentation.of_finiteType.mp hft)
  obtain ⟨q,hq,hle,hout,hd⟩ := curve_through_point m (π*g)
    (mul_ne_zero hπ hg) (m.mul_mem_right g hπm)
  obtain ⟨Q,hQ,he⟩ := ho q hq (fun h => hout (q.mul_mem_left π h))
  exact ⟨q,Q,hq,hQ,he,hle,fun h => hout (q.mul_mem_right g h),hd⟩

end LeanK6.IntegralTensors

