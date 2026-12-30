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

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp

public section

/-!
# The weighted trace identity detects the flip

This is the algebraic last step of §7.2. The theorem
`LeanK6.TraceBounds.transported_trace_identity` proves `HasTraceIdentity`
for the operator in the manuscript. The multiplicity spaces can have
unequal dimensions, including dimension zero.
-/

namespace LeanK6.TracePairing
open Matrix
open scoped Kronecker

variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]

/-- The flip in a basis indexed by `ι`. -/
@[expose] def swapMatrix (ι : Type*) [DecidableEq ι] (K : Type*) [Zero K] [One K] :
    Matrix (ι × ι) (ι × ι) K :=
  Matrix.of fun x y => if y = x.swap then 1 else 0

@[simp] theorem swap_apply (a b c d : ι) :
    swapMatrix ι K (a,b) (c,d) = if c = b ∧ d = a then 1 else 0 := by
  simp [swapMatrix, Prod.mk.injEq]

variable [Fintype ι]

/-- Matrix units and their transposes give the permutation matrix, not
a projector onto the diagonal. -/
theorem sum_units :
    (∑ a : ι, ∑ b : ι, (single a b (1 : K)) ⊗ₖ (single b a (1 : K))) =
      swapMatrix ι K := by
  ext ⟨i,j⟩ ⟨r,s⟩
  simp [Matrix.sum_apply, Matrix.single, ite_and, swapMatrix, eq_comm, and_comm]

/-- The ordinary trace of a Kronecker product tested against the flip. -/
theorem trace_swap (f g : Matrix ι ι K) :
    trace ((f ⊗ₖ g) * swapMatrix ι K) = trace (f * g) := by
  simp [trace, Matrix.mul_apply, Fintype.sum_prod_type, swapMatrix, ite_and]

/-- Local form of the weighted trace identity on a diagonal pair of blocks. -/
@[expose] def LocalTest (N w : K) (T : Matrix (ι × ι) (ι × ι) K) : Prop :=
  ∀ f g : Matrix ι ι K,
    (w * w) * trace ((f ⊗ₖ g) * T) = N * (w * trace (f * g))

/-- Matrix-unit tests determine the whole diagonal block.
The test has two weights on the left and just one on the right. -/
theorem local_iff {N w : K} (hw : w ≠ 0) (T : Matrix (ι × ι) (ι × ι) K) :
    LocalTest N w T ↔ T = (N / w) • swapMatrix ι K := by
  constructor
  · intro h
    ext ⟨a,b⟩ ⟨c,d⟩
    have e := h (single c a 1) (single d b 1)
    rw [single_kronecker_single, one_mul, trace_single_mul, one_smul,
        trace_single_mul, one_smul] at e
    rw [Matrix.smul_apply, smul_eq_mul, swap_apply]
    simp only [single, Matrix.of_apply] at e
    have e' : w * (w * T (a,b) (c,d)) =
        w * (N * (if c = b ∧ d = a then 1 else 0)) := by
      simpa only [← mul_assoc, mul_comm N w, and_comm, eq_comm] using e
    have e'' := mul_left_cancel₀ hw e'
    apply mul_left_cancel₀ hw
    rw [e'', ← mul_assoc, mul_div_cancel₀ _ hw]
  · rintro rfl f g
    rw [Matrix.mul_smul, trace_smul, trace_swap, smul_eq_mul]
    field_simp

/-- Explicit Casimir presentation using the trace-dual matrix units. -/
theorem casimir_eq {N w : K} (hw : w ≠ 0) {T : Matrix (ι × ι) (ι × ι) K}
    (h : LocalTest N w T) :
    T = N • (∑ a : ι, ∑ b : ι,
      (single a b (1 : K)) ⊗ₖ (w⁻¹ • (single b a (1 : K)))) := by
  rw [(local_iff hw T).mp h, div_eq_mul_inv, mul_smul, ← sum_units]
  simp only [Finset.smul_sum, Matrix.kronecker_smul]

/-- Coordinate form of the flip operator applied to a vector. -/
theorem apply_flip {N w : K} (hw : w ≠ 0) {T : Matrix (ι × ι) (ι × ι) K}
    (h : LocalTest N w T) (v : ι × ι → K) (a b : ι) :
    (T *ᵥ v) (a,b) = (N / w) * v (b,a) := by
  rw [(local_iff hw T).mp h]
  simp [Matrix.mulVec, dotProduct, swapMatrix]

/-- Every nonempty multiplicity space supplies an explicit eigenvector. -/
theorem eigenvector {N w : K} (hw : w ≠ 0) {T : Matrix (ι × ι) (ι × ι) K}
    (h : LocalTest N w T) (i : ι) :
    ∃ v : ι × ι → K, v ≠ 0 ∧ T *ᵥ v = (N / w) • v := by
  refine ⟨fun _ => 1, fun e => ?_, ?_⟩
  · exact one_ne_zero (congrFun e (i,i))
  · funext ⟨a,b⟩
    exact apply_flip hw h _ a b

/-- A fixed entry of every power equals the corresponding power of the ratio. -/
theorem power_entry {N w : K} (hw : w ≠ 0) {T : Matrix (ι × ι) (ι × ι) K}
    (h : LocalTest N w T) (a : ι) (m : ℕ) :
    (T ^ m) (a,a) (a,a) = (N / w) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ']
    change (T *ᵥ fun z => (T ^ m) z (a,a)) (a,a) = _
    rw [apply_flip hw h, ih]

section Family
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {M : I → Type*} [∀ i, Fintype (M i)]

/-- Matrix coordinates on each simple multiplicity space. -/
abbrev Blocks (M : I → Type*) (K : Type*) :=
  ∀ i : I, Matrix (M i) (M i) K

/-- Matrix coordinates on each pair of simple multiplicity spaces. -/
abbrev PairBlocks (M : I → Type*) (K : Type*) :=
  ∀ i j : I, Matrix (M i × M j) (M i × M j) K

/-- The tensor-product trace identity, explicitly retaining all simple
labels and arbitrary multiplicities. -/
@[expose] def HasTraceIdentity (N : K) (w : I → K) (T : PairBlocks M K) : Prop :=
  ∀ f g : Blocks M K,
    (∑ i, ∑ j, w i * w j * trace ((f i ⊗ₖ g j) * T i j)) =
      N * (∑ i, w i * trace (f i * g i))

theorem restrict_pair {N : K} {w : I → K} {T : PairBlocks M K}
    (h : HasTraceIdentity N w T) (i j : I)
    (f : Matrix (M i) (M i) K) (g : Matrix (M j) (M j) K) :
    w i * w j * trace ((f ⊗ₖ g) * T i j) =
      N * (w i * trace (f * (Pi.single j g : Blocks M K) i)) := by
  have e := h (Pi.single i f) (Pi.single j g)
  rw [Fintype.sum_eq_single i, Fintype.sum_eq_single j, Fintype.sum_eq_single i] at e
  · simpa using e
  · intro k hk
    simp [Pi.single_eq_of_ne hk]
  · intro k hk
    simp [Pi.single_eq_of_ne hk]
  · intro k hk
    simp [Pi.single_eq_of_ne hk]

theorem restrict_diagonal {N : K} {w : I → K} {T : PairBlocks M K}
    (h : HasTraceIdentity N w T) (i : I) :
    LocalTest N (w i) (T i i) := by
  intro f g
  simpa using restrict_pair h i i f g

variable [∀ i, DecidableEq (M i)]

theorem zero_off_diagonal {N : K} {w : I → K} {T : PairBlocks M K}
    (h : HasTraceIdentity N w T) (hw : ∀ i, w i ≠ 0) {i j : I} (hne : i ≠ j) :
    T i j = 0 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  have e := restrict_pair h i j (single c a 1) (single d b 1)
  rw [single_kronecker_single, one_mul, trace_single_mul, one_smul] at e
  apply mul_left_cancel₀ (mul_ne_zero (hw i) (hw j))
  simpa [Pi.single_eq_of_ne hne] using e

theorem diagonal {N : K} {w : I → K} {T : PairBlocks M K}
    (h : HasTraceIdentity N w T) (hw : ∀ i, w i ≠ 0) (i : I) :
    T i i = (N / w i) • swapMatrix (M i) K :=
  (local_iff (hw i) _).mp (restrict_diagonal h i)

end Family
end LeanK6.TracePairing
