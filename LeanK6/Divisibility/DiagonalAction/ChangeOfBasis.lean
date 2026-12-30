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
public import LeanK6.Algebra.Antipode.Action
public import LeanK6.TensorNorms.Filtrations.Rebuild
public import LeanK6.Algebra.Splittings.Decomposition
public import LeanK6.TensorNorms.Lifting

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.EndComparison

open Matrix Module LeanK6.GroundField LeanK6.LocalBridge
open LeanK6.Power.Half LeanK6.TraceBounds.Center
open LeanK6.Statements.Lifting
open scoped Kronecker

set_option autoImplicit false

variable {K V W : Type} [Field K] [Fintype V] [Fintype W]

def turn (A : Matrix (V × V) (V × V) K) : Matrix (V × V) (V × V) K :=
  Matrix.of fun a c => A (c.1,a.1) (a.2,c.2)

omit [Fintype W] in
theorem turn_basis (p : Matrix W V K) (i : Matrix V W K)
    (A : Matrix (V × V) (V × V) K) :
    turn ((iᵀ ⊗ₖ p) * A * (pᵀ ⊗ₖ i)) =
      (p ⊗ₖ p) * turn A * (i ⊗ₖ i) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [turn,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Matrix.transpose_apply,Finset.sum_mul]
  conv_lhs => enter [2, u]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring

variable {ι : Type} [Fintype ι]
    (x : Slot ι → K) (U : ι → Matrix (V × V) (V × V) K)

def traceTurn : Matrix (V × V) (V × V) K :=
  ∑ h, Matrix.trace (rightMul x h) • turn (U h)

omit [Fintype V] in
theorem traceTurn_apply (a b c d : V) :
    traceTurn x U (a,b) (c,d) =
      Matrix.trace (coefficient x (fun h => U h (c,a) (b,d))) := by
  simp only [traceTurn,Matrix.sum_apply,Matrix.smul_apply,turn,Matrix.of_apply,
    coefficient,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,mul_comm]

omit [Fintype W] in
theorem traceTurn_basis (p : Matrix W V K) (i : Matrix V W K)
    (U' : ι → Matrix (W × W) (W × W) K)
    (h : ∀ z, (iᵀ ⊗ₖ p) * U z * (pᵀ ⊗ₖ i) = U' z) :
    (p ⊗ₖ p) * traceTurn x U * (i ⊗ₖ i) = traceTurn x U' := by
  simp only [traceTurn,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
    ← turn_basis,h]

theorem conjugate_commutes (p : Matrix W V K) (i : Matrix V W K)
    (A T : Matrix V V K) (B : Matrix W W K)
    (h : T * A = A * T) (hp : p * A = B * p) (hi : i * B = A * i) :
    p * T * i * B = B * (p * T * i) := by
  rw [Matrix.mul_assoc _ i,hi,← Matrix.mul_assoc,Matrix.mul_assoc p T,h,
    ← Matrix.mul_assoc,hp,Matrix.mul_assoc B,Matrix.mul_assoc B]

theorem conjugate_pow [DecidableEq V] [DecidableEq W] (p : Matrix W V K) (i : Matrix V W K)
    (hpi : p * i = 1) (hip : i * p = 1) (T : Matrix V V K) (n : ℕ) :
    (p * T * i) ^ n = p * T ^ n * i := by
  induction n with
  | zero => rw [pow_zero,pow_zero,Matrix.mul_one,hpi]
  | succ n ih =>
    rw [pow_succ,pow_succ,ih,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ i p,
      hip,Matrix.mul_one,Matrix.mul_assoc p]

open LeanK6.TraceBounds LeanK6.TracePairing
variable {n : ℕ} {d m : Fin n → ℕ} {H : Type} [Ring H] [HopfAlgebra K H]
  (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
  [DecidableEq V] (A : Action (matrixTable d) K V)

theorem change_dual_product (p : Matrix (Coord d m) V K) (i : Matrix V (Coord d m) K)
    (hp : p ∈ arrows A (actionOnBlocks K d m))
    (hi : i ∈ arrows (actionOnBlocks K d m) A)
    (hpi : p * i = 1) (z : BlockIx d) :
    (iᵀ ⊗ₖ p) * ((dual b hb A).tensor (read_valid b hb) A).mat z * (pᵀ ⊗ₖ i) =
      uAction m (read b) z := by
  have e := arrows.tensor (read_valid b hb) (dual_arrow b hb hi) hp z
  rw [e,Matrix.mul_assoc,← Matrix.mul_kronecker_mul,← Matrix.transpose_mul,hpi,
    Matrix.transpose_one,Matrix.one_kronecker_one,Matrix.mul_one]
  exact congrFun (word_eq b hb m) z

theorem traceTurn_diagonal (m : Fin n → ℕ) :
    traceTurn (read b) (uAction m (read b)) = bent (TraceBounds.diagonal m (read b)) := by
  ext ⟨a,b'⟩ ⟨c,d'⟩
  rw [traceTurn_apply]
  change _ = Matrix.trace (TraceBounds.diagonal m (read b) (c,d') (a,b'))
  rw [diagonal_entry]

theorem conjugate_diagonal (p : Matrix (Coord d m) V K) (i : Matrix V (Coord d m) K)
    (hp : p ∈ arrows A (actionOnBlocks K d m))
    (hi : i ∈ arrows (actionOnBlocks K d m) A)
    (hpi : p * i = 1) :
    (p ⊗ₖ p) * traceTurn (read b) ((dual b hb A).tensor (read_valid b hb) A).mat * (i ⊗ₖ i) =
      bent (TraceBounds.diagonal m (read b)) := by
  rw [← traceTurn_diagonal b m]
  exact traceTurn_basis _ _ p i _ (change_dual_product b hb A p i hp hi hpi)

theorem commute_after_change (p : Matrix (Coord d m) V K) (i : Matrix V (Coord d m) K)
    (hp : p ∈ arrows A (actionOnBlocks K d m))
    (hi : i ∈ arrows (actionOnBlocks K d m) A)
    (T : Matrix (V × V) (V × V) K)
    (h : ∀ a c, T * (A.mat a ⊗ₖ A.mat c) = (A.mat a ⊗ₖ A.mat c) * T) :
    CommutesWithUnits (D := SimpleCoord d) (M := SimpleCoord m) ((p ⊗ₖ p) * T * (i ⊗ₖ i)) := by
  apply commutes_of_equivariant
  intro u v
  refine conjugate_commutes _ _ _ _ _ (h u v) ?_ ?_
  · rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,hp u,hp v]
    rfl
  · have hi' (j : BlockIx d) : i * rho K m j = A.mat j * i := hi j
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,hi' u,hi' v]

end LeanK6.Divisibility.EndComparison
end

