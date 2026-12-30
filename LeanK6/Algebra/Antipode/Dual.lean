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

public import LeanK6.Algebra.Antipode.TraceDualElement
public import Mathlib.LinearAlgebra.Basis.Defs

public section

/-!
# Trace-dual bases in §7.2

Matrix units detect the operator coefficient by coefficient. This also
gives the presentation using any pair of trace-dual bases.
-/

namespace LeanK6.TracePairing
open Matrix
open scoped Kronecker

variable {K : Type*} [Field K]

/-- The trace-dual of E_ab on a block of weight w is E_ba / w. -/
theorem unit_trace_dual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : K} (hw : w ≠ 0) (a b : ι) (X : Matrix ι ι K) :
    w * trace (X * (w⁻¹ • single b a 1)) = X a b := by
  rw [trace_mul_comm, Matrix.smul_mul, trace_smul, trace_single_mul,
    one_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hw, one_mul]

variable {I : Type*} [Fintype I] {M : I → Type*}
    [∀ i, Fintype (M i)] {w : I → K} {N : K}
    {Z : Type*} [Fintype Z]

/-- Coordinates in the basis u are given by weighted pairing with v. -/
@[expose] def TraceDual (w : I → K) (u : Module.Basis Z K (Blocks M K))
    (v : Z → Blocks M K) : Prop :=
  ∀ (X : Blocks M K) (z : Z), u.repr X z = ∑ i, w i * trace (X i * v z i)

/-- Contracting a pair of trace-dual bases recovers the weighted trace. -/
theorem dual_test {u : Module.Basis Z K (Blocks M K)} {v : Z → Blocks M K}
    (huv : TraceDual w u v) (f g : Blocks M K) :
    ∑ z, (∑ i, w i * trace (f i * u z i)) *
      (∑ j, w j * trace (g j * v z j)) = ∑ i, w i * trace (f i * g i) := by
  simp_rw [← huv g]
  conv_rhs => rw [← u.sum_repr g]
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => ?_
  ac_rfl

theorem identity_of_trace_dual {u : Module.Basis Z K (Blocks M K)} {v : Z → Blocks M K}
    (huv : TraceDual w u v) (N : K) :
    HasTraceIdentity N w (fun i j => N • ∑ z, u z i ⊗ₖ v z j) := by
  intro f g
  rw [← dual_test huv f g]
  simp only [Matrix.mul_smul, ← Matrix.mul_kronecker_mul,
    Matrix.trace_smul, Matrix.trace_sum, Matrix.trace_kronecker, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => ?_
  ac_rfl

variable [DecidableEq I] [∀ i, DecidableEq (M i)]

/-- The weighted trace pairing on the commuting algebra of V is nondegenerate. -/
theorem trace_ext (hw : ∀ i, w i ≠ 0) {A B : Blocks M K}
    (h : ∀ f : Blocks M K, (∑ i, w i * trace (f i * A i)) =
      ∑ i, w i * trace (f i * B i)) : A = B := by
  funext i
  ext a b
  have e := h (Pi.single i (single b a 1))
  rw [Fintype.sum_eq_single i, Fintype.sum_eq_single i] at e
  · simp only [Pi.single_eq_same, trace_single_mul, one_smul] at e
    exact mul_left_cancel₀ (hw i) e
  all_goals
    intro j hj
    simp [Pi.single_eq_of_ne hj]

/-- Independent matrix-unit tests separate operators on the product. -/
theorem pair_ext (hw : ∀ i, w i ≠ 0) {A B : PairBlocks M K}
    (h : ∀ f g : Blocks M K,
      (∑ i, ∑ j, w i * w j * trace ((f i ⊗ₖ g j) * A i j)) =
      ∑ i, ∑ j, w i * w j * trace ((f i ⊗ₖ g j) * B i j)) : A = B := by
  funext i j
  ext ⟨a,b⟩ ⟨c,d⟩
  have e := h (Pi.single i (single c a 1)) (Pi.single j (single d b 1))
  rw [Fintype.sum_eq_single i, Fintype.sum_eq_single j,
    Fintype.sum_eq_single i, Fintype.sum_eq_single j] at e
  · simp only [Pi.single_eq_same, single_kronecker_single, one_mul,
      trace_single_mul, one_smul] at e
    exact mul_left_cancel₀ (mul_ne_zero (hw i) (hw j)) e
  all_goals
    intro k hk
    simp [Pi.single_eq_of_ne hk]

/-- A prescribed pairing with every f ⊠ g determines the operator. -/
theorem pair_unique (hw : ∀ i, w i ≠ 0) {A B : PairBlocks M K}
    (ha : HasTraceIdentity N w A) (hb : HasTraceIdentity N w B) : A = B :=
  pair_ext hw fun f g => (ha f g).trans (hb f g).symm

/-- In arbitrary trace-dual bases the operator is N times their canonical tensor. -/
theorem eq_of_trace_dual (hw : ∀ i, w i ≠ 0) {A : PairBlocks M K}
    (h : HasTraceIdentity N w A) {u : Module.Basis Z K (Blocks M K)}
    {v : Z → Blocks M K} (huv : TraceDual w u v) :
    A = fun i j => N • ∑ z, u z i ⊗ₖ v z j :=
  pair_unique hw h (identity_of_trace_dual huv N)

end LeanK6.TracePairing
