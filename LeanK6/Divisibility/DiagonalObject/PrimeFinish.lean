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

public import LeanK6.Algebra.GroundField
public import LeanK6.Divisibility.PrimeValuations.ValuationConclusion

public section

/-! # From local prime bounds to divisibility over the original field -/

noncomputable section
namespace LeanK6.TraceBounds.Stage
open LeanK6.GroundField LeanK6.TracePairing

/-- Local arithmetic conclusion of §7 for primes dividing the dimension of a given simple
module. The word and the norm may depend on the prime. -/
@[expose] def PrimeBound (F : Type*) [Field F] : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) →
    ∀ (x : Slot (BlockIx d) → F), Valid (matrixTable d) x →
      ∀ (J : Fin n) (p : ℕ) [Fact p.Prime], p ∣ d J →
        (d J).factorization p ≤ (∑ i, (d i)^2).factorization p

theorem split_degree_of_prime {F : Type*} [Field F] (h : PrimeBound F) :
    SplitDegreeBound F := by
  intro n d hd ht J
  have hi : d J ≠ 0 := (hd J).out
  have hN : (∑ i, (d i)^2) ≠ 0 := by
    rw [← card_blockIx]
    exact Nat.ne_of_gt (Fintype.card_pos_iff.mpr
      ⟨⟨J,⟨0,Nat.pos_of_ne_zero hi⟩,⟨0,Nat.pos_of_ne_zero hi⟩⟩⟩)
  apply dvd_of_local_inequalities hN hi
  intro p hp
  by_cases hJ : p ∣ d J
  · obtain ⟨x,hx⟩ := ht
    let := Fact.mk hp
    exact h n d hd x hx J p hJ
  · rw [Nat.factorization_eq_zero_of_not_dvd hJ]
    exact Nat.zero_le _

theorem degree_of_prime
    {F H V : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [Ring H] [HopfAlgebra F H] [FiniteDimensional F H] [IsSemisimpleRing H]
    [AddCommGroup V] [Module H V] [Module F V] [IsScalarTower F H V] [IsSimpleModule H V]
    (h : PrimeBound (AlgebraicClosure ℚ)) :
    Module.finrank F V ∣ Module.finrank F H :=
  reduceToAlgebraicClosure (V := V) (fun _ _ e => tableOfHopf e)
    (split_degree_of_prime h)

end LeanK6.TraceBounds.Stage
