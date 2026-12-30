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

/-! # Surjectivity on the closed orbit and extension of scalars (§5.4) -/
@[expose] public section
noncomputable section
namespace LeanK6.Closure
open LeanK6.IntegralTensors PrimeSpectrum

variable {A D K E : Type*} [CommRing A] [CommRing D] [Field K] [IsAlgClosed K]
    [Field E] [IsAlgClosed E]

theorem maximal_in_constructible [IsJacobsonRing A] (s : Set (PrimeSpectrum A))
    (hs : Topology.IsConstructible s) (hn : s.Nonempty) :
    ∃ m : PrimeSpectrum A, m.asIdeal.IsMaximal ∧ m ∈ s := by
  obtain ⟨T,hT⟩ := exists_constructibleSetData_iff.mpr hs
  obtain ⟨p,hp⟩ := hn
  rw [← hT, ConstructibleSetData.toSet] at hp ⊢
  obtain ⟨C,hC,hm⟩ := Set.mem_iUnion₂.mp hp
  change p ∈ zeroLocus (Set.range C.g) \ zeroLocus {C.f} at hm
  have hne : C.f ∉ p.asIdeal.jacobson := by
    rw [isJacobsonRing_iff_prime_eq.mp inferInstance _ p.isPrime]
    exact fun h => hm.2 (Set.singleton_subset_iff.mpr h)
  rw [Ideal.jacobson,Ideal.mem_sInf] at hne
  push Not at hne
  obtain ⟨m,⟨hle,hmax⟩,hout⟩ := hne
  refine ⟨⟨m,hmax.isPrime⟩,hmax,Set.mem_iUnion₂.mpr ⟨C,hC,?_,?_⟩⟩
  · exact (show Set.range C.g ⊆ (p.asIdeal : Set A) from hm.1).trans hle
  · exact fun h => hout (Set.singleton_subset_iff.mp h)

/-- A constructible image containing all closed points contains every point. -/
theorem surj_of_closed [IsJacobsonRing A] (f : A →+* D) (hf : f.FinitePresentation)
    (h : ∀ m : Ideal A, m.IsMaximal → ∃ q : Ideal D, q.IsPrime ∧ q.comap f = m)
    (p : Ideal A) (hp : p.IsPrime) :
    ∃ q : Ideal D, q.IsPrime ∧ q.comap f = p := by
  have hu : (⟨p,hp⟩ : PrimeSpectrum A) ∈ Set.range (PrimeSpectrum.comap f) := by
    by_contra hn
    obtain ⟨m,hm,he⟩ := maximal_in_constructible _ (isConstructible_range_comap hf).compl
      ⟨⟨p,hp⟩,hn⟩
    obtain ⟨q,hq,hqm⟩ := h m.asIdeal hm
    exact he ⟨⟨q,hq⟩,PrimeSpectrum.ext hqm⟩
  obtain ⟨q,hq⟩ := hu
  exact ⟨q.asIdeal,q.isPrime,congrArg PrimeSpectrum.asIdeal hq⟩

variable [Algebra K A] [Algebra.FiniteType K A]

/-- Base change a surjection to any algebraically closed extension.
The target map may have arbitrary prime kernel. -/
theorem surj_base (f : A →+* D) (hf : f.FiniteType)
    (h : ∀ ρ : A →ₐ[K] K, ∃ φ : D →+* K, φ.comp f = ρ.toRingHom)
    (v : A →+* E) : ∃ w : D →+* E, w.comp f = v := by
  have hJ : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  have hN := Algebra.FiniteType.isNoetherianRing K A
  have hm (m : Ideal A) (hm : m.IsMaximal) : ∃ q : Ideal D, q.IsPrime ∧ q.comap f = m := by
    let _ := Ideal.Quotient.field m
    have hfin : Module.Finite K (A ⧸ m) :=
      finite_of_finite_type_of_isJacobsonRing K _
    let j : A ⧸ m →ₐ[K] K := IsAlgClosed.lift
    obtain ⟨φ,hφ⟩ := h (j.comp (Ideal.Quotient.mkₐ K m))
    refine ⟨RingHom.ker φ,RingHom.ker_isPrime φ,?_⟩
    ext a
    change φ (f a) = 0 ↔ a ∈ m
    rw [← RingHom.comp_apply,hφ]
    change j (Ideal.Quotient.mk m a) = 0 ↔ a ∈ m
    rw [map_eq_zero_iff j (fun _ _ h => j.injective h),Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨q,hq,he⟩ := surj_of_closed f (RingHom.FinitePresentation.of_finiteType.mp hf)
    hm (RingHom.ker v) (RingHom.ker_isPrime v)
  obtain ⟨w,hw⟩ := point_above_prime f hf (RingHom.ker v) q he
    (RingHom.kerLift v) (RingHom.kerLift_injective v) (RingHom.id E)
  exact ⟨w,RingHom.ext fun a => hw a⟩

end LeanK6.Closure
