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
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.RingTheory.Spectrum.Prime.Jacobson

/-!
# The dimension formula used for a curve over a DVR (§5.3)

The proof uses Zariski's main theorem. In a domain of local dimension one the closed
point above a nonzero element is isolated in its fiber. Quasi-finiteness then holds at
the generic point as well. Finite type over the residue field supplies Jacobson and
Noetherian hypotheses and in particular gives the usual finite residue degree at the
closed point.
-/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors

open PrimeSpectrum
variable {O A : Type*} [CommRing O] [CommRing A] [IsDomain A] [Algebra O A]
    [Algebra.FiniteType O A]

/-- A smaller prime over the same base point must be the closed point
itself. The generic point cannot contain the nonzero element. -/
theorem isolated_curve_point (m : Ideal A) [m.IsMaximal] (hd : m.height = 1)
    (π : O) (hπ : algebraMap O A π ≠ 0) (hm : algebraMap O A π ∈ m) :
    Algebra.QuasiFiniteAt O m := by
  let q : PrimeSpectrum A := ⟨m, inferInstance⟩
  let p := q.comap (algebraMap O A)
  let e := PrimeSpectrum.preimageHomeomorphFiber O A p
  let x : PrimeSpectrum.comap (algebraMap O A) ⁻¹' {p} := ⟨q, rfl⟩
  have hN : IsNoetherianRing (p.asIdeal.Fiber A) :=
    Algebra.FiniteType.isNoetherianRing p.asIdeal.ResidueField _
  have hJ : IsJacobsonRing (p.asIdeal.Fiber A) :=
    isJacobsonRing_of_finiteType (A := p.asIdeal.ResidueField)
  apply Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber (R := O) q
  change IsOpen {x}
  rw [← e.isOpen_image, Set.image_singleton,
    (PrimeSpectrum.isOpen_singleton_tfae_of_isNoetherian_of_isJacobsonRing (e x)).out
      1 3 rfl rfl]
  constructor
  · rw [← Set.image_singleton, e.isClosed_image]
    have hc := (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mpr
      (show m.IsMaximal from inferInstance)
    convert hc.preimage (continuous_subtypeVal (p := fun z =>
      z ∈ PrimeSpectrum.comap (algebraMap O A) ⁻¹' {p})) using 1
    ext z
    exact Subtype.ext_iff
  · rintro _ y hys rfl
    change y = e x
    apply e.symm.injective
    rw [e.symm_apply_apply]
    have hy := hys.map e.symm.continuous
    rw [e.symm_apply_apply, subtype_specializes_iff, ← le_iff_specializes] at hy
    let z := e.symm y
    have hz : z.val.asIdeal ≤ m := hy
    apply Subtype.ext
    apply PrimeSpectrum.ext
    change z.val.asIdeal = m
    by_contra hn
    have : m.FiniteHeight := ⟨.inr (by rw [hd]; exact ENat.one_ne_top)⟩
    have hz0 : z.val.asIdeal.height = 0 := by
      have hh := Ideal.height_strict_mono_of_isPrime_of_isPrime (lt_of_le_of_ne hz hn)
      rwa [hd, Order.lt_one_iff] at hh
    have heq : z.val.comap (algebraMap O A) = p := z.property
    have hzπ : π ∈ (z.val.comap (algebraMap O A)).asIdeal := by rw [heq]; exact hm
    change algebraMap O A π ∈ z.val.asIdeal at hzπ
    rw [Ideal.height_eq_zero_iff_eq_bot.mp hz0, Ideal.mem_bot] at hzπ
    exact hπ hzπ

/-- The dimension-one case of the dimension formula. Here K is the
fraction field of the base in the application and L that of the curve. -/
theorem curve_fraction_field (m : Ideal A) [m.IsMaximal] (hd : m.height = 1)
    (π : O) (hπ : algebraMap O A π ≠ 0) (hm : algebraMap O A π ∈ m)
    (K L : Type*) [Field K] [Field L] [Algebra O K] [Algebra O L] [Algebra A L]
    [Algebra K L] [IsScalarTower O A L] [IsScalarTower O K L] [IsFractionRing A L] :
    Module.Finite K L := by
  have hq := isolated_curve_point m hd π hπ hm
  have h₀ : Algebra.QuasiFiniteAt O (⊥ : Ideal A) :=
    Algebra.QuasiFiniteAt.of_le (bot_le : (⊥ : Ideal A) ≤ m)
  have hL : IsLocalization (⊥ : Ideal A).primeCompl L := by
    rw [Ideal.primeCompl_bot]
    exact ‹IsFractionRing A L›
  let e := IsLocalization.algEquiv (⊥ : Ideal A).primeCompl
    (Localization.AtPrime (⊥ : Ideal A)) L
  have hO : Algebra.QuasiFinite O L :=
    (Algebra.QuasiFinite.iff_of_algEquiv (e.restrictScalars O)).mp h₀
  have hK := Algebra.QuasiFinite.of_restrictScalars O K L
  exact Module.Finite.of_quasiFinite

end LeanK6.IntegralTensors

