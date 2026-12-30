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

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 6800

namespace LeanK6.Divisibility.Algebraic

namespace EtaleSection

variable {K : Type} [Field K] {T : Type} [CommRing T]

theorem generic_point {R : Type} [CommRing R] [Algebra R T] [Algebra.QuasiFinite R T]
    (K : Type) [Field K] [IsAlgClosed K] [Algebra R K] [IsFractionRing R K]
    (p : Ideal T) [p.IsPrime] (hp : p.comap (algebraMap R T) = ⊥) :
    ∃ g : T →ₐ[R] K, RingHom.ker g.toRingHom = p := by
  have hinj : Function.Injective (algebraMap R p.ResidueField) := by
    rw [RingHom.injective_iff_ker_eq_bot,IsScalarTower.algebraMap_eq R T p.ResidueField,
      ← RingHom.comap_ker,Ideal.ker_algebraMap_residueField,hp]
  let i : K →+* p.ResidueField := IsFractionRing.lift hinj
  let := i.toAlgebra
  have : IsScalarTower R K p.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap hinj a).symm
  have : Algebra.QuasiFinite K p.ResidueField :=
    Algebra.QuasiFinite.of_restrictScalars R K p.ResidueField
  have : Module.Finite K p.ResidueField := .of_quasiFinite
  let e : K ≃ₐ[K] p.ResidueField := AlgEquiv.ofBijective (Algebra.ofId K p.ResidueField)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨(e.symm.restrictScalars R).toAlgHom.comp (IsScalarTower.toAlgHom R T p.ResidueField),?_⟩
  ext t
  change e.symm (algebraMap T p.ResidueField t) = 0 ↔ t ∈ p
  rw [map_eq_zero_iff e.symm e.symm.injective,Ideal.algebraMap_residueField_eq_zero]

theorem image_mem (O : ValuationSubring K) [Algebra O T] (g : T →ₐ[O] K)
    (q : Ideal T) (hq : q.IsPrime) (h : q.comap (algebraMap O T) = IsLocalRing.maximalIdeal O)
    (hker : RingHom.ker g.toRingHom ≤ q) (t : T) : g t ∈ O := by
  by_contra he
  have hn : g t ≠ 0 := fun h0 => he (h0.symm ▸ O.zero_mem)
  obtain ⟨ha,hm⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp
    (O.inv_mem_nonunits_iff.mpr (.inr he))
  let a : O := ⟨(g t)⁻¹,ha⟩
  have hqf : algebraMap O T a ∈ q := by
    change a ∈ q.comap (algebraMap O T)
    rw [h]
    exact hm
  have hsub : t * algebraMap O T a - 1 ∈ q := by
    apply hker
    change g (t * algebraMap O T a - 1) = 0
    rw [map_sub,map_mul,g.commutes,map_one]
    exact sub_eq_zero.mpr (mul_inv_cancel₀ hn)
  have h1 := q.sub_mem (q.mul_mem_left t hqf) hsub
  rw [sub_sub_cancel] at h1
  exact (q.ne_top_iff_one.mp hq.ne_top) h1

theorem section_at (O : ValuationSubring K) [IsAlgClosed K] [Algebra O T]
    [Module.Flat O T] [Algebra.QuasiFinite O T] (q : Ideal T) (hq : q.IsPrime)
    (h : q.comap (algebraMap O T) = IsLocalRing.maximalIdeal O) :
    ∃ g : T →ₐ[O] O, (IsLocalRing.maximalIdeal O).comap g.toRingHom = q := by
  have : q.LiesOver (IsLocalRing.maximalIdeal O) := ⟨h.symm⟩
  obtain ⟨p,hpq,hp,hp0⟩ := Ideal.exists_ideal_le_liesOver_of_le q
    (bot_le : (⊥ : Ideal O) ≤ IsLocalRing.maximalIdeal O)
  obtain ⟨g,hg⟩ := generic_point (R := O) K p (p.over_def (⊥ : Ideal O)).symm
  have hm := image_mem O g q hq h (hg.symm ▸ hpq)
  let s : T →ₐ[O] O := {
    toRingHom := g.toRingHom.codRestrict O hm
    commutes' a := Subtype.ext (g.commutes a)
  }
  refine ⟨s,?_⟩
  ext t
  change s t ∈ IsLocalRing.maximalIdeal O ↔ t ∈ q
  rw [← h,Ideal.mem_comap]
  have hs : t - algebraMap O T (s t) ∈ q := by
    apply hpq
    rw [← hg,RingHom.mem_ker]
    change g (t - algebraMap O T (s t)) = 0
    rw [map_sub,g.commutes]
    exact sub_self _
  exact ⟨fun ha => sub_add_cancel t (algebraMap O T (s t)) ▸ q.add_mem hs ha,
    fun ht => sub_sub_cancel t (algebraMap O T (s t)) ▸ q.sub_mem ht hs⟩

end EtaleSection

theorem etale_section {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]
    (O : ValuationSubring K) [Algebra ℂ O] [IsScalarTower ℂ O K]
    {T : Type} [CommRing T] [Algebra ℂ T] (f : O →ₐ[ℂ] T) (hf : f.toRingHom.Etale)
    (q : Ideal T) (hq : q.IsPrime) (h : q.comap f.toRingHom = IsLocalRing.maximalIdeal O) :
    ∃ g : T →ₐ[ℂ] O, g.comp f = AlgHom.id ℂ O := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower ℂ O T := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  have : Algebra.Etale O T := hf
  obtain ⟨g,_⟩ := EtaleSection.section_at O q hq h
  exact ⟨g.restrictScalars ℂ,AlgHom.ext fun a => g.commutes a⟩

end LeanK6.Divisibility.Algebraic
end
