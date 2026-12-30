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

public import LeanK6.InvariantTensors.InvariantProjection.Covariance
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Polynomial coordinates for averaging on one general linear group -/

@[expose] public section
noncomputable section
namespace LeanK6.InvariantProjection
open MvPolynomial
variable {D R : Type*} [Fintype D] [DecidableEq D] [CommRing R]

abbrev Poly (D R : Type*) [CommRing R] := MvPolynomial (D × D) R

/-- The matrix of independent indeterminates. -/
def generic (D R : Type*) [CommRing R] : Matrix D D (Poly D R) :=
  Matrix.of fun i j => X (i,j)

def Δ (D R : Type*) [Fintype D] [DecidableEq D] [CommRing R] : Poly D R :=
  (generic D R).det

omit [Fintype D] [DecidableEq D] in
@[simp] theorem generic_apply (i j : D) : generic D R i j = X (i,j) := rfl

/-- The substitution on the entries of a matrix given by right multiplication by g. -/
def right (g : Matrix D D R) : Matrix (D × D) (D × D) R :=
  Matrix.of fun a b => if a.1 = b.1 then g b.2 a.2 else 0

omit [Fintype D] in
theorem transpose_right (g : Matrix D D R) :
    (right g).transpose = right g.transpose := by
  ext a b
  simp [right, eq_comm]

@[simp] theorem subst_right_X (g : Matrix D D R) (i j : D) :
    subst (right g) (X (i,j)) = ∑ k, X (i,k) * C (g k j) := by
  rw [subst_X, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [right, mul_comm]
  · intro k _ hk
    simp [right, Ne.symm hk]

theorem subst_det (g : Matrix D D R) :
    subst (right g) (Δ D R) = Δ D R * C g.det := by
  let f := (subst (right g)).toRingHom
  have he : (generic D R).map f = generic D R * g.map C := by
    apply Matrix.ext
    intro i j
    change subst (right g) (X (i,j)) = _
    rw [subst_right_X, Matrix.mul_apply]
    rfl
  change f (generic D R).det = (generic D R).det * C g.det
  rw [RingHom.map_det]
  change ((generic D R).map f).det = _
  rw [he, Matrix.det_mul, RingHom.map_det]
  rfl

theorem subst_det_pow (g : Matrix D D R) (r : ℕ) :
    subst (right g) (Δ D R ^ r) = C (g.det ^ r) * Δ D R ^ r := by
  rw [map_pow, subst_det, mul_pow, mul_comm, map_pow]

theorem pair_det_subst (g : Matrix D D R) (r : ℕ) (P : Poly D R) :
    pair (subst (right g) P) (Δ D R ^ r) = g.det ^ r * pair P (Δ D R ^ r) := by
  rw [pair_subst, transpose_right, subst_det_pow, Matrix.det_transpose, pair_C_mul_right]

/-- The substitution may be evaluated on an arbitrary matrix, including singular ones. -/
theorem eval_subst_right (g M : Matrix D D R) (P : Poly D R) :
    eval (fun i => M i.1 i.2) (subst (right g) P) =
      eval (fun i => (M * g) i.1 i.2) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rcases i with ⟨i,j⟩
    rw [map_mul, map_mul, map_mul, hp, subst_right_X]
    simp [Matrix.mul_apply]

theorem eval_det (M : Matrix D D R) :
    eval (fun i => M i.1 i.2) (Δ D R) = M.det := by
  unfold Δ
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

end LeanK6.InvariantProjection

