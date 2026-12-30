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

public section

/-!
# The last bend in §7.2

The action of the diagonal object on invariant insertions and the multiplicity
decomposition of the bent operator give the weighted trace identity.
-/

namespace LeanK6.TracePairing
open Matrix
open scoped Kronecker

variable {K : Type*} [Field K] {B : Type*} [Fintype B]

section Bend
variable {V : Type*} [Fintype V]

/-- In a basis and its dual, the vectors have coefficients f(c,a) and g(d,b),
respectively. -/
@[expose] def insertion (L : (V × V) → (V × V) → Matrix B B K)
    (f g : Matrix V V K) : Matrix B B K :=
  ∑ u, ∑ x, (f ⊗ₖ g) u x • L u x

/-- First close the B leg by trace, then bend the outer two legs.
Here u=(c,d) is the column and x=(a,b) the row of the bent map. -/
@[expose] def bent (L : (V × V) → (V × V) → Matrix B B K) :
    Matrix (V × V) (V × V) K :=
  Matrix.of fun x u => trace (L u x)

theorem trace_bent (L : (V × V) → (V × V) → Matrix B B K)
    (f g : Matrix V V K) :
    trace ((f ⊗ₖ g) * bent L) = trace (insertion L f g) := by
  simp only [insertion, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  rfl

theorem trace_bent_of_scalar [DecidableEq B]
    (L : (V × V) → (V × V) → Matrix B B K)
    (f g : Matrix V V K)
    (h : insertion L f g = trace (f*g) • (1 : Matrix B B K)) :
    trace ((f ⊗ₖ g) * bent L) = (Fintype.card B : K) * trace (f*g) := by
  rw [trace_bent, h, trace_smul, trace_one, smul_eq_mul, mul_comm]

end Bend

section Blocks
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (D : I → Type*) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable {M : I → Type*} [∀ i, Fintype (M i)]

/-- A basis for the representation: simple label, basis index in the
simple representation, basis index in its multiplicity space. -/
abbrev Carrier (D : I → Type*) (M : I → Type*) := Σ z : Sigma D, M z.1

@[expose] def amplify (f : Blocks M K) : Matrix (Carrier D M) (Carrier D M) K :=
  Matrix.blockDiagonal' (fun z : Sigma D => f z.1)

theorem trace_amplify_mul (f g : Blocks M K) :
    trace (amplify D f * amplify D g) =
      ∑ i, (Fintype.card (D i) : K) * trace (f i * g i) := by
  unfold amplify
  rw [← Matrix.blockDiagonal'_mul, Matrix.trace_blockDiagonal', Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ _ : D i, trace (f i * g i)) = _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

abbrev Raw (D : I → Type*) (M : I → Type*) (K : Type*) :=
  Matrix (Carrier D M × Carrier D M) (Carrier D M × Carrier D M) K

/-- The diagonal compression in the simple-factor coordinates. -/
@[expose] def slice (T : Raw D M K) (z t : Sigma D) :
    Matrix (M z.1 × M t.1) (M z.1 × M t.1) K :=
  Matrix.of fun a b =>
    T (⟨z,a.1⟩,⟨t,a.2⟩) (⟨z,b.1⟩,⟨t,b.2⟩)

theorem diagonal_amplify (f g : Blocks M K) (T : Raw D M K)
    (z t : Sigma D) (a : M z.1) (b : M t.1) :
    ((amplify D f ⊗ₖ amplify D g) * T) (⟨z,a⟩,⟨t,b⟩) (⟨z,a⟩,⟨t,b⟩) =
      ((f z.1 ⊗ₖ g t.1) * slice D T z t) (a,b) (a,b) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sigma (ι := Sigma D),
    Matrix.kronecker_apply]
  rw [Fintype.sum_eq_single z]
  · apply Finset.sum_congr rfl
    intro c _
    rw [Fintype.sum_eq_single t]
    · simp [amplify, slice]
    · intro t' hne
      simp [amplify, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hne)]
  · intro z' hne
    simp [amplify, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hne)]

/-- For amplified endomorphisms, the trace test depends only on the diagonal compressions
of the operator. -/
theorem trace_pair (f g : Blocks M K) (T : Raw D M K)
    (A : PairBlocks M K)
    (h : ∀ z t : Sigma D, slice D T z t = A z.1 t.1) :
    trace ((amplify D f ⊗ₖ amplify D g) * T) =
      ∑ i, ∑ j, (Fintype.card (D i) : K) * (Fintype.card (D j) : K) *
        trace ((f i ⊗ₖ g j) * A i j) := by
  have tr : trace ((amplify D f ⊗ₖ amplify D g) * T) =
      ∑ z : Sigma D, ∑ t : Sigma D,
        trace ((f z.1 ⊗ₖ g t.1) * A z.1 t.1) := by
    simp only [trace, diag_apply, Fintype.sum_prod_type,
      Fintype.sum_sigma (ι := Sigma D), diagonal_amplify, h]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_comm]
  rw [tr]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ _ : D i, ∑ t : Sigma D,
    trace ((f i ⊗ₖ g t.1) * A i t.1)) = _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (Fintype.card (D i) : K) *
    (∑ _ : D j, trace ((f i ⊗ₖ g j) * A i j)) = _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- The scalar identity for invariant insertions and the block decomposition of the bent
map give the weighted trace hypothesis of the Casimir theorem. -/
theorem tested_of_insertion [DecidableEq B]
    (L : (Carrier D M × Carrier D M) → (Carrier D M × Carrier D M) →
      Matrix B B K)
    (T : PairBlocks M K)
    (hL : ∀ f g : Blocks M K,
      insertion L (amplify D f) (amplify D g) =
        trace (amplify D f * amplify D g) • (1 : Matrix B B K))
    (hT : ∀ z t : Sigma D, slice D (bent L) z t = T z.1 t.1) :
    HasTraceIdentity (Fintype.card B : K) (fun i => (Fintype.card (D i) : K)) T := by
  intro f g
  rw [← trace_pair D f g (bent L) T hT, trace_bent_of_scalar _ _ _ (hL f g),
    trace_amplify_mul]

end Blocks
end LeanK6.TracePairing
