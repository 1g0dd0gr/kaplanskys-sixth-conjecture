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

public import LeanK6.Algebra.Antipode.Compression
public import LeanK6.Algebra.Antipode.Insertion
public import LeanK6.Algebra.GroundField

public section

/-!
# Representation matrices of a split table

Simple coordinates are kept separate from the multiplicities. The matrix of a
simple-factor unit is an inclusion times a projection; it intertwines every
endomorphism on the multiplicity spaces.
-/

noncomputable section
namespace LeanK6.LocalBridge

open Matrix LeanK6.GroundField LeanK6.TracePairing

variable {K : Type*} [Field K]

variable {k X : Type*} [Field k] [Fintype X] [DecidableEq X]

/-- Right multiplication by the h-th dual basis vector in the dual algebra. -/
@[expose] def rightMul (x : Slot X → k) (h : X) : Matrix X X k :=
  Matrix.of fun i j => comul x i j h

/-- The right counit identity makes multiplication by the counit the identity. -/
theorem rightMul_counit (t : Table X) (x : Slot X → k) (hx : Valid t x) :
    (∑ h, counit x h • rightMul x h) = 1 := by
  obtain ⟨_,_,_,_,_,_,hr,_,_⟩ := hx
  ext i j
  simpa [Matrix.sum_apply, rightMul, smul_eq_mul, Matrix.one_apply, mul_comm]
    using hr i j

section Coordinates
variable {n : ℕ} {d : Fin n → ℕ}

abbrev SimpleCoord (d : Fin n → ℕ) (i : Fin n) := Fin (d i)
abbrev Coord (d m : Fin n → ℕ) := Carrier (SimpleCoord d) (SimpleCoord m)

end Coordinates

section Columns

variable {J : Type*} [Fintype J] [DecidableEq J]
variable {M : J → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]

/-- Injection of a multiplicity block. -/
@[expose] def injCol (M : J → Type*) [∀ j, DecidableEq (M j)] (K : Type*) [Field K] (j : J) :
    Matrix (Sigma M) (M j) K :=
  incl (Function.Embedding.sigmaMk j) K

omit [Fintype J] [∀ j, Fintype (M j)] in
theorem injCol_apply (j : J) (x : Sigma M) (b : M j) :
    injCol M K j x b = if x = ⟨j,b⟩ then 1 else 0 := by
  simp [injCol, incl]

theorem injCol_disjoint {j l : J} (h : j ≠ l) :
    (injCol M K j)ᵀ * injCol M K l = 0 := by
  ext a b
  simp [Matrix.mul_apply, injCol_apply, h.symm]

theorem injCol_basis :
    (∑ j, injCol M K j * (injCol M K j)ᵀ) = 1 := by
  ext x y
  rcases x with ⟨k,a⟩
  rw [Matrix.sum_apply, Fintype.sum_eq_single k]
  · rw [Matrix.mul_apply, Fintype.sum_eq_single a]
    · simp [injCol_apply, Matrix.one_apply, eq_comm]
    · intro j hj
      simp [injCol_apply,hj.symm]
  · intro j hj
    simp [Matrix.mul_apply, injCol_apply, hj.symm]

theorem block_injCol (g : ∀ j, Matrix (M j) (M j) K) (j : J) :
    blockDiagonal' g * injCol M K j = injCol M K j * g j := by
  ext x b
  rcases x with ⟨l,a⟩
  by_cases he : l = j
  · subst l
    simp [Matrix.mul_apply, injCol_apply, Matrix.blockDiagonal'_apply]
  · simp [Matrix.mul_apply, injCol_apply, Matrix.blockDiagonal'_apply, he]

theorem injCol_block (g : ∀ j, Matrix (M j) (M j) K) (j : J) :
    (injCol M K j)ᵀ * blockDiagonal' g = g j * (injCol M K j)ᵀ := by
  have h := congrArg Matrix.transpose (block_injCol (fun k => (g k)ᵀ) j)
  simpa only [Matrix.transpose_mul, Matrix.blockDiagonal'_transpose,
    Matrix.transpose_transpose] using h

end Columns

variable {n : ℕ} {d : Fin n → ℕ}

abbrev Copies (d m : Fin n → ℕ) (z : Sigma (SimpleCoord d)) := SimpleCoord m z.1

/-- Representation of a matrix unit in its simple block, repeated across
the multiplicity of that block, and zero on the other blocks. -/
@[expose] def rho (K : Type*) [Field K] (m : Fin n → ℕ) (a : BlockIx d) :
    Matrix (Coord d m) (Coord d m) K :=
  injCol (Copies d m) K ⟨a.1,a.2.1⟩ * (injCol (Copies d m) K ⟨a.1,a.2.2⟩)ᵀ

theorem rho_commute (m : Fin n → ℕ) (a : BlockIx d)
    (g : Blocks (SimpleCoord m) K) :
    rho K m a * amplify (SimpleCoord d) g = amplify (SimpleCoord d) g * rho K m a := by
  unfold rho amplify
  rw [Matrix.mul_assoc, injCol_block, ← Matrix.mul_assoc (blockDiagonal' _), block_injCol,
    Matrix.mul_assoc]

theorem rho_unit (m : Fin n → ℕ) :
    (∑ a, ((matrixTable d).unitCoeff a : K) • rho K m a) = 1 := by
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type, matrixTable, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simpa only [rho, Fintype.sum_sigma] using (injCol_basis (K := K) (M := Copies d m))

theorem rho_mul (m : Fin n → ℕ) (a b : BlockIx d) :
    rho K m a * rho K m b =
      ∑ z, ((matrixTable d).mulCoeff a b z : K) • rho K m z := by
  rcases a with ⟨i,s,t⟩
  rcases b with ⟨j,u,w⟩
  by_cases hij : i = j
  · subst j
    by_cases htu : t = u
    · subst u
      rw [Fintype.sum_sigma, Fintype.sum_eq_single i]
      · simp only [Fintype.sum_prod_type, matrixTable, true_and, Fin.val_inj,
          Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_smul, one_smul, zero_smul]
        rw [Fintype.sum_eq_single s]
        · simp only [true_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true, rho]
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (injCol _ _ _)ᵀ]
          simp only [injCol, incl_leftInverse, Matrix.one_mul]
        · intro j hj
          simp [hj.symm]
      · intro j hj
        simp [matrixTable, hj.symm]
    · have hd : (⟨i,t⟩ : Sigma (SimpleCoord d)) ≠ ⟨i,u⟩ := by simp [htu]
      simp only [rho]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (injCol _ _ _)ᵀ, injCol_disjoint hd]
      simp [matrixTable, Fin.val_inj, htu]
  · have hd : (⟨i,t⟩ : Sigma (SimpleCoord d)) ≠ ⟨j,u⟩ := by simp [hij]
    simp only [rho]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (injCol _ _ _)ᵀ, injCol_disjoint hd]
    simp [matrixTable,hij]

end LeanK6.LocalBridge
