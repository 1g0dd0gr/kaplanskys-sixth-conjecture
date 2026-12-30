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
public import LeanK6.InvariantTensors.StructureConstants.ScalarImageFinite
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.KrullDimension.Basic

/-!
Equality of the dimensions of the fixed-unit, dual-preserving scalar parameter group
and its image in the trivalent gauge. No domain hypothesis is imposed on the
coordinate rings.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity Order

private theorem lift_chain {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] (l : LTSeries (PrimeSpectrum A)) (p : PrimeSpectrum B)
    (hp : p.asIdeal.under A = l.head.asIdeal) :
    ∃ L : LTSeries (PrimeSpectrum B), L.length = l.length ∧ L.head = p := by
  induction l using RelSeries.inductionOn generalizing p with
  | singleton q => exact ⟨RelSeries.singleton _ p,rfl,rfl⟩
  | cons l q lt ih =>
    change p.asIdeal.under A = q.asIdeal at hp
    have hlt : q.asIdeal < l.head.asIdeal := lt
    obtain ⟨J,hJ,hprime,hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime
      l.head.asIdeal p.asIdeal (hp ▸ hlt.le)
    let j : PrimeSpectrum B := ⟨J,hprime⟩
    have hj : p < j := by
      apply lt_of_le_of_ne hJ
      intro e
      exact hlt.ne (hp.symm.trans ((congrArg (Ideal.under A) e).trans hc))
    obtain ⟨L,hlen,hh⟩ := ih j hc
    refine ⟨L.cons p (by simpa [hh] using hj),by simpa using hlen,rfl⟩

private theorem equal_dim {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] (hinj : Function.Injective (algebraMap A B)) :
    ringKrullDim A = ringKrullDim B := by
  apply le_antisymm
  · change (⨆ (l : LTSeries (PrimeSpectrum A)), (l.length : WithBot ℕ∞)) ≤ _
    apply iSup_le
    intro l
    have h : (⊥ : Ideal B).under A = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp hinj
    obtain ⟨P,_,hP,hlo⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal (⊥ : Ideal B)
      (h ▸ bot_le)
    obtain ⟨L,hl,_⟩ := lift_chain l (⟨P,hP⟩ : PrimeSpectrum B) hlo
    exact hl ▸ L.length_le_krullDim
  · apply krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A B))
    intro p q h
    exact Ideal.IsIntegral.under_lt_under (R := A) (I := p.asIdeal) (J := q.asIdeal) h

theorem scalar_image_dimension {S k : Type} [Fintype S] [DecidableEq S] [Field k]
    (D : Shape S) (F : Rules S) :
    ringKrullDim (D.scalarGaugeImage F (k := k)) =
      ringKrullDim (D.scalarCoordinatesOverField (k := k)) := by
  rw [← D.scalarSource_is_actual (k := k) F]
  let A := D.scalarGaugeImage F (k := k)
  let B := D.scalarSourceOverImage F (k := k)
  letI : Module.Finite A B := D.scalarSource_finite F
  change ringKrullDim A = ringKrullDim B
  letI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  apply equal_dim (A := A) (B := B)
  intro a b e
  exact Subtype.ext (congrArg (fun q : B => q.val) e)

end LeanK6.Structure.Shape
