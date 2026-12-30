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
public import LeanK6.Divisibility.TraceEstimates.Spectrum
public import LeanK6.Algebra.GroundFieldReduction

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility
open LeanK6.GroundField LeanK6.TraceBounds Module
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500

open LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds.External LeanK6.TraceBounds.Center
open LeanK6.Ultra LeanK6.TracePairing
open scoped TensorProduct

/-- Given a single split Hopf table over ℚbar, perform the same
construction for an arbitrary prime. -/
theorem every_prime (cost : Stage.CostInput) (estimate : PartialTraceEstimate)
    (n : ℕ) (d : Fin n → ℕ)
    (hd : ∀ i, NeZero (d i)) (y : Slot (BlockIx d) → AlgebraicClosure ℚ)
    (hy : Valid (matrixTable d) y) (J : Fin n) (p : ℕ) (hp : p.Prime) :
    (d J).factorization p ≤ (∑ i, (d i)^2).factorization p := by
  let := hd
  let := Fact.mk hp
  let K := Local p
  let H := SplitAlg K d
  let e : H ≃ₐ[K] SplitAlg K d := AlgEquiv.refl
  let b := splitBasis e
  let hb := split_fits e
  let x : Slot (BlockIx d) → K := scalarEmbedding p ∘ y
  have hx : Valid (matrixTable d) x := valid_scalar p hy
  let := hopfOfTable b (matrixTable d) x hb hx
  have hx' : read b = x := read_rebuild b hb x hx
  have hs : Function.Involutive (HopfAlgebra.antipode K (A := H)) := by
    apply Diagonal.involutive_of_table b
    change Diagonal.InvolutiveTable (read b)
    rw [hx']
    exact (AntipodeTrace.involutive_table hd y hy).map (scalarEmbedding p)
  let be := b.tensorProduct b
  let hbe := times_fits b b hb hb
  let := hopfOfTable be (times (matrixTable d) (matrixTable d)) (grid (read b) (cop (read b)))
    hbe (grid_valid (read_valid b hb) (cop_valid b hb hs))
  obtain ⟨he,hse⟩ := exists_exterior b hb hs
  have hg : ∃ z : Slot (BlockIx d) → AlgebraicClosure ℚ,
      Valid (matrixTable d) z ∧ read b = scalarEmbedding p ∘ z :=
    ⟨y,hy,hx'⟩
  exact Divisibility.realized_of_cost estimate cost (hb:=hb) hs hbe hse he (tensorOfSplit K d d e e) hg J

/-- The prime-by-prime inequality in Theorem 7.3 for every split table.
The denominator is the dimension of the selected simple. -/
def PrimeInequalities : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℕ) (_hd : ∀ i, NeZero (d i))
    (y : Slot (BlockIx d) → AlgebraicClosure ℚ) (_hy : Valid (matrixTable d) y)
    (J : Fin n) (p : ℕ) (_hp : p.Prime),
    (d J).factorization p ≤ (∑ i, (d i)^2).factorization p

/-- Application of the central norms and Lemma 7.2 to a fixed split table. -/
theorem Argument.primes (cost : Stage.CostInput) (estimate : PartialTraceEstimate) :
    PrimeInequalities :=
  every_prime cost estimate

/-- Collect the inequalities over all primes for each simple summand. -/
theorem split_degree (bounds : PrimeInequalities) : SplitDegreeBound (AlgebraicClosure ℚ) := by
  rintro n d hd ⟨x,hx⟩ J
  have hi := (hd J).out
  have hN : (∑ i, (d i)^2 : ℕ) ≠ 0 := by
    rw [← card_blockIx]
    exact (Fintype.card_pos_iff.mpr ⟨⟨J,anchor hd J,anchor hd J⟩⟩).ne'
  exact dvd_of_local_inequalities hN hi (bounds n d hd x hx J)

/-- Theorem 7.3 over the algebraic closure of ℚ. -/
theorem theorem_7_3_qbar (split : SplitDegreeBound (AlgebraicClosure ℚ)) (A V : Type)
    [Ring A] [HopfAlgebra (AlgebraicClosure ℚ) A]
    [FiniteDimensional (AlgebraicClosure ℚ) A] [IsSemisimpleRing A]
    [AddCommGroup V] [Module A V] [Module (AlgebraicClosure ℚ) V]
    [IsScalarTower (AlgebraicClosure ℚ) A V] [IsSimpleModule A V] :
    finrank (AlgebraicClosure ℚ) V ∣ finrank (AlgebraicClosure ℚ) A := by
  obtain ⟨n,d,hd,⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed
    (AlgebraicClosure ℚ) A
  exact degree_dvd_of_blocks e V (split n d hd (tableOfHopf e))

/-- Theorem 7.3 over the original field, given the central norms of
Section 5. This is the application of Lemma 2.1 in the final sentence. -/
theorem degree_of_cost {F H V : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [Ring H] [HopfAlgebra F H] [FiniteDimensional F H] [IsSemisimpleRing H]
    [AddCommGroup V] [Module H V] [Module F V] [IsScalarTower F H V] [IsSimpleModule H V]
    (cost : Stage.CostInput) : finrank F V ∣ finrank F H :=
  Statements.lemma_2_1 (theorem_7_3_qbar (split_degree
    (Argument.primes cost (Argument.partial_traces Argument.products (@proposition_7_1)))))

end LeanK6.Divisibility
