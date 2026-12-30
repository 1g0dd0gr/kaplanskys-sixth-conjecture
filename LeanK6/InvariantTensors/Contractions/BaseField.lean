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

public import LeanK6.InvariantTensors.Contractions.Ambient
public import LeanK6.InvariantTensors.Contractions.PadicIntegral
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! # The discrete valuation ring of a finite field of definition (§5.3) -/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors.Orbit
open LeanK6.GroundField

variable {p : ℕ} [hp : Fact p.Prime]

theorem mem_integers_iff (x : PadicAlgCl p) : x ∈ integers p ↔ ‖x‖ ≤ 1 := by
  rw [integral_iff, LeanK6.IntegralTensors.local_iff]
  have hpos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.out.one_lt)
  constructor
  · rintro (rfl|h)
    · simp
    by_contra! hn
    exact (not_lt_of_ge h) (div_neg_of_neg_of_pos (neg_neg_of_pos (Real.log_pos hn)) hpos)
  · intro h
    exact Or.inr (div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) h)) hpos.le)

variable {K : Type*} [Field K] [Algebra (Padic p) K]
    (ι : K →ₐ[Padic p] PadicAlgCl p)

/-- Integers of the field of definition, tested under the chosen embedding. -/
def baseRing : ValuationSubring K := (integers p).comap ι.toRingHom

theorem mem_baseRing (x : K) : x ∈ baseRing ι ↔ ‖ι x‖ ≤ 1 :=
  mem_integers_iff _

def into_integers : baseRing ι →+* integers p :=
  (ι.toRingHom.comp (baseRing ι).subtype).codRestrict (integers p) (fun x => x.property)

variable [Algebra (PadicInt p) K] [IsScalarTower (PadicInt p) (Padic p) K]

def baseMap : PadicInt p →+* baseRing ι :=
  (algebraMap (PadicInt p) K).codRestrict (baseRing ι) fun x => by
    rw [mem_baseRing,IsScalarTower.algebraMap_apply (PadicInt p) (Padic p) K,
      ι.commutes,PadicAlgCl.norm_extends]
    exact x.property

theorem base_finite [FiniteDimensional (Padic p) K] :
    let _ := (baseMap ι).toAlgebra
    Module.Finite (PadicInt p) (baseRing ι) := by
  let _ := (baseMap ι).toAlgebra
  have hT : IsScalarTower (PadicInt p) (baseRing ι) K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let C := integralClosure (PadicInt p) K
  have hc : Module.Finite (PadicInt p) C :=
    IsIntegralClosure.finite (PadicInt p) (Padic p) K C
  let f : baseRing ι →ₗ[PadicInt p] C :=
    (((Algebra.linearMap (baseRing ι) K).restrictScalars (PadicInt p))).codRestrict
      C.toSubmodule (fun x =>
        integral_of_embedding_norm_le_one ι _ ((mem_baseRing ι _).mp x.property))
  exact Module.Finite.of_injective f (fun _ _ h => Subtype.ext (congrArg (fun y : C => (y : K)) h))

omit [Algebra (PadicInt p) K] [IsScalarTower (PadicInt p) (Padic p) K] in
theorem inverse_outside {π : baseRing ι} (hne : π ≠ 0) (hnu : ¬ IsUnit π) :
    (ι (π : K))⁻¹ ∉ integers p := by
  intro h
  have hin : (π : K)⁻¹ ∈ baseRing ι := by
    change ι ((π : K)⁻¹) ∈ integers p
    rwa [map_inv₀]
  apply hnu
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hin⟩,?_⟩
  exact Subtype.ext (mul_inv_cancel₀ (show (π : K) ≠ 0 from
    fun h => hne (Subtype.ext h)))

theorem base_dvr [FiniteDimensional (Padic p) K] : IsDiscreteValuationRing (baseRing ι) := by
  let _ := (baseMap ι).toAlgebra
  have hf : Module.Finite (PadicInt p) (baseRing ι) := base_finite ι
  have hn : IsNoetherianRing (baseRing ι) := isNoetherianRing_iff.mpr <| isNoetherian_of_tower (PadicInt p) (inferInstance : IsNoetherian (PadicInt p) (baseRing ι))
  have hc : (p : baseRing ι) ≠ 0 := by
    intro h
    have h' := congrArg (into_integers ι) h
    have h'' := congrArg (integers p).subtype h'
    simp only [map_natCast,map_zero] at h''
    exact (Nat.cast_ne_zero.mpr hp.out.ne_zero) h''
  have hnf : ¬ IsField (baseRing ι) := by
    intro he
    obtain ⟨b,hb⟩ := he.mul_inv_cancel hc
    have h := congrArg ((integers p).subtype.comp (into_integers ι)) hb
    rw [map_mul,map_natCast,map_one] at h
    have h' := eq_inv_of_mul_eq_one_right h
    apply inv_prime_not_integral (p := p)
    rw [← h']
    exact (into_integers ι b).property
  exact ((IsDiscreteValuationRing.TFAE (baseRing ι) hnf).out 2 1 rfl rfl).mp (inferInstance : ValuationRing (baseRing ι))

end LeanK6.IntegralTensors.Orbit
