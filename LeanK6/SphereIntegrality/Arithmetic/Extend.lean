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

public import LeanK6.SphereIntegrality.Arithmetic.PadicEmbedding
public import Mathlib.RingTheory.Adjoin.Field
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.Algebra.Polynomial.Cardinal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open Cardinal Polynomial
open scoped Cardinal Polynomial
namespace LeanK6.PeriodMaps.Puncture.Arithmetic
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false

/-! # Extending a prescribed image of a single coefficient

Both the algebraic and transcendental cases are included: in the latter
case the two minimal polynomials are both zero.
-/
variable {R K L : Type} [CommRing R] [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]

theorem extend (a : R →+* K) (b : R →+* L) (ha : Function.Injective a)
    (hb : Function.Injective b) (hr : #R ≤ ℵ₀) (hk : #K = 𝔠) (hl : #L = 𝔠) :
    ∃ σ : K ≃+* L, ∀ z, σ (a z) = b z := by
  letI : Algebra R K := a.toAlgebra
  letI : Algebra R L := b.toAlgebra
  letI : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr ha
  letI : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr hb
  letI : Nontrivial R := RingHom.domain_nontrivial a
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis R L
  have h₁ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hr
    (by rw [hk]; exact aleph0_lt_continuum)
  have h₂ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hr
    (by rw [hl]; exact aleph0_lt_continuum)
  obtain ⟨e⟩ := Cardinal.eq.mp (h₁.symm.trans (hk.trans (hl.symm.trans h₂)))
  let A := Algebra.adjoin R (Set.range (Subtype.val : s → K))
  let B := Algebra.adjoin R (Set.range (Subtype.val : t → L))
  let i : A ≃ₐ[R] B := (hs.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv R e)).trans
    ht.1.aevalEquiv
  letI : IsAlgClosure A K := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  letI : IsAlgClosure B L := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  refine ⟨IsAlgClosure.equivOfEquiv K L i.toRingEquiv,fun z => ?_⟩
  have q := IsAlgClosure.equivOfEquiv_algebraMap K L i.toRingEquiv (algebraMap R A z)
  rw [show i.toRingEquiv (algebraMap R A z) = algebraMap R B z from i.commutes z] at q
  exact q

variable [CharZero K] [CharZero L]

theorem root_map (x : K) (f : ℚ[X]) (hf : minpoly ℚ x = f) :
    ∃ a : AdjoinRoot f →+* K, Function.Injective a ∧ a (AdjoinRoot.mk f X) = x := by
  subst f
  let i := (AlgEquiv.adjoinSingletonEquivAdjoinRootMinpoly ℚ x).symm
  refine ⟨(Algebra.adjoin ℚ {x}).val.toRingHom.comp i.toRingEquiv.toRingHom,
    Subtype.val_injective.comp i.injective,?_⟩
  exact AdjoinRoot.Minpoly.coe_toAdjoin_mk_X (R:=ℚ) (x:=x)

theorem specialize (hk : #K = 𝔠) (hl : #L = 𝔠) {x : K} {y : L}
    (h : minpoly ℚ x = minpoly ℚ y) : ∃ σ : K ≃+* L, σ x = y := by
  let f := minpoly ℚ y
  obtain ⟨a,ha,ea⟩ := root_map x f h
  obtain ⟨b,hb,eb⟩ := root_map y f rfl
  have hr : #(AdjoinRoot f) ≤ ℵ₀ := calc
    #(AdjoinRoot f) ≤ #(ℚ[X]) := mk_le_of_surjective AdjoinRoot.mk_surjective
    _ = ℵ₀ := by rw [Polynomial.cardinalMk_eq_max, mk_eq_aleph0 ℚ,max_self]
  obtain ⟨σ,hσ⟩ := extend a b ha hb hr hk hl
  exact ⟨σ,by rw [← ea,hσ,eb]⟩

end LeanK6.PeriodMaps.Puncture.Arithmetic
