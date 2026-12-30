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

public import LeanK6.Moduli.Stacks.Properness.FiniteDiagonal
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Finiteness.Quotient

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Algebraic
open Affine Polynomial

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Algebra ℂ B]

theorem integral_of_valuations (q : B)
    (h : ∀ (K : Type) [Field K] [Algebra ℂ K] (g : B →ₐ[ℂ] K) (O : ValuationSubring K),
      (∀ a, g (algebraMap A B a) ∈ O) → g q ∈ O) : IsIntegral A q := by
  by_contra hq
  let S : Submonoid B := {
    carrier := {b | ∃ p : A[X], p.Monic ∧ aeval q p = b}
    one_mem' := ⟨1,monic_one,map_one _⟩
    mul_mem' := by
      rintro _ _ ⟨p,hp,rfl⟩ ⟨p',hp',rfl⟩
      exact ⟨p * p',hp.mul hp',map_mul _ _ _⟩ }
  have hS : Disjoint (↑(⊥ : Ideal B) : Set B) ↑S := by
    apply Set.disjoint_left.mpr
    rintro b hb ⟨p,hp,hb'⟩
    exact hq ⟨p,hp,hb'.trans (Ideal.mem_bot.mp hb)⟩
  obtain ⟨P,hP,_,hd⟩ := Ideal.exists_le_prime_disjoint ⊥ S hS
  let K := FractionRing (B ⧸ P)
  let g := IsScalarTower.toAlgHom ℂ B K
  have hn : g q ∉ (integralClosure A K).toSubring := by
    rintro ⟨p,hp,he⟩
    change aeval ((IsScalarTower.toAlgHom A B K) q) p = 0 at he
    rw [aeval_algHom_apply] at he
    apply Set.disjoint_left.mp hd _ (show aeval q p ∈ S from ⟨p,hp,rfl⟩)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply IsFractionRing.injective (B ⧸ P) K
    rw [map_zero]
    exact he
  obtain ⟨O,hO,hbad⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
  refine hbad (h K g O fun a => hO ?_)
  change algebraMap B K (algebraMap A B a) ∈ (integralClosure A K).toSubring
  rw [← IsScalarTower.algebraMap_apply A B K]
  exact isIntegral_algebraMap

variable {U R : Affine} {s t : Regular R U}

theorem UniqueDiagonalExtension.finite (h : UniqueDiagonalExtension s t) :
    FiniteDiagonal s t := by
  let f := s.pair t
  let := f.pullCoord.toRingHom.toAlgebra
  have : IsScalarTower ℂ (U.prod U).Coord R.Coord :=
    IsScalarTower.of_algebraMap_eq fun c => (f.pullCoord.commutes c).symm
  apply RingHom.IsIntegral.to_finite _ (Algebra.FiniteType.of_restrictScalars_finiteType ℂ
    (U.prod U).Coord R.Coord)
  intro q
  apply integral_of_valuations (A := (U.prod U).Coord) q
  intro K _ _ g O hO
  let r := push g R.universal
  have hg : g = evaluate r := coord_ext (push_evaluate r).symm
  have hg' (a : (U.prod U).Coord) : evaluate (f.app r) a ∈ O := by
    rw [← f.evaluate_pullCoord,← hg]
    exact hO a
  have hC (c : ℂ) : algebraMap ℂ K c ∈ O := by
    simpa only [AlgHom.commutes] using hg' (algebraMap ℂ (U.prod U).Coord c)
  let := integralAlgebra O hC
  let := integralTower O hC
  have hi (i : (U.prod U).I) : (f.app r).val i ∈ O := by
    simpa only [evaluate_coord] using hg' ((U.prod U).universal.val i)
  rw [show f = s.pair t from rfl, Regular.pair_app] at hi
  obtain ⟨x,hx⟩ := (generic_iff O (s.app r)).mpr fun i => hi (.inl i)
  obtain ⟨y,hy⟩ := (generic_iff O (t.app r)).mpr fun i => hi (.inr i)
  obtain ⟨d,⟨_,_,hd⟩,_⟩ := h K O x y r hx.symm hy.symm
  rw [hg,← hd,generic,← comp_evaluate]
  exact (evaluate d q).property

theorem finiteDiagonal_iff_extension :
    FiniteDiagonal s t ↔ UniqueDiagonalExtension s t :=
  ⟨FiniteDiagonal.extension, UniqueDiagonalExtension.finite⟩

end LeanK6.Divisibility.Algebraic
end
