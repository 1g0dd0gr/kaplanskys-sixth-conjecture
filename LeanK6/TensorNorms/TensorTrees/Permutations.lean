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

public import LeanK6.TensorNorms.SimpleObjects.Bends

/-! # Moving the associativity and unit comparisons through a tree -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.Power.Half.Double LeanK6.Simple Matrix
open scoped Kronecker

variable {K A B C X Y Z E V : Type} [Field K] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

theorem move_assoc (r : Matrix X A K) (s : Matrix Y B K) (t : Matrix Z C K) :
    perm K (Equiv.prodAssoc X Y Z) * ((r ⊗ₖ s) ⊗ₖ t) =
      (r ⊗ₖ (s ⊗ₖ t)) * perm K (Equiv.prodAssoc A B C) := by
  ext ⟨x,y,z⟩ ⟨⟨a,b⟩,c⟩
  rw [perm_mul,mul_perm]
  exact mul_assoc _ _ _

theorem move_assoc_inv (r : Matrix A X K) (s : Matrix B Y K) (t : Matrix C Z K) :
    ((r ⊗ₖ s) ⊗ₖ t) * perm K (Equiv.prodAssoc X Y Z).symm =
      perm K (Equiv.prodAssoc A B C).symm * (r ⊗ₖ (s ⊗ₖ t)) := by
  ext ⟨⟨a,b⟩,c⟩ ⟨x,y,z⟩
  rw [mul_perm,perm_mul]
  exact mul_assoc _ _ _

theorem associate_column (r : Matrix X A K) (s : Matrix Y B K) (t : Matrix Z C K)
    (q : Matrix (A × B) E K) (v : Matrix (E × C) V K) :
    perm K (Equiv.prodAssoc X Y Z) * ((((r ⊗ₖ s) * q) ⊗ₖ t) * v) =
      (r ⊗ₖ (s ⊗ₖ t)) * (((q ⊗ₖ (1 : Matrix C C K)) * v).submatrix
        (Equiv.prodAssoc A B C).symm id) := by
  have he : (((r ⊗ₖ s) * q) ⊗ₖ t) = ((r ⊗ₖ s) ⊗ₖ t) * (q ⊗ₖ (1 : Matrix C C K)) := by
    rw [← mul_kronecker_mul,Matrix.mul_one]
  rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,move_assoc,← perm_mul_mat]
  simp only [Matrix.mul_assoc]

theorem associate_row (r : Matrix A X K) (s : Matrix B Y K) (t : Matrix C Z K)
    (q : Matrix E (A × B) K) (v : Matrix V (E × C) K) :
    (v * ((q * (r ⊗ₖ s)) ⊗ₖ t)) * perm K (Equiv.prodAssoc X Y Z).symm =
      (v * (q ⊗ₖ (1 : Matrix C C K))).submatrix id (Equiv.prodAssoc A B C).symm *
        (r ⊗ₖ (s ⊗ₖ t)) := by
  have he : ((q * (r ⊗ₖ s)) ⊗ₖ t) = (q ⊗ₖ (1 : Matrix C C K)) * ((r ⊗ₖ s) ⊗ₖ t) := by
    rw [← mul_kronecker_mul,Matrix.one_mul]
  rw [he,Matrix.mul_assoc,Matrix.mul_assoc,move_assoc_inv,← mul_perm_mat]
  simp only [Matrix.mul_assoc]

theorem right_column (r : Matrix X A K) (s : Matrix Y B K) (t : Matrix Z C K)
    (q : Matrix (B × C) E K) (v : Matrix (A × E) V K) :
    (r ⊗ₖ (s ⊗ₖ t)) * (((1 : Matrix A A K) ⊗ₖ q) * v) =
      (r ⊗ₖ ((s ⊗ₖ t) * q)) * v := by
  rw [← Matrix.mul_assoc,← mul_kronecker_mul,Matrix.mul_one]

theorem right_row (r : Matrix A X K) (s : Matrix B Y K) (t : Matrix C Z K)
    (q : Matrix E (B × C) K) (v : Matrix V (A × E) K) :
    v * ((1 : Matrix A A K) ⊗ₖ q) * (r ⊗ₖ (s ⊗ₖ t)) =
      v * (r ⊗ₖ (q * (s ⊗ₖ t))) := by
  rw [Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul]

variable {r : Matrix Unit E K} {s : Matrix E Unit K} (hr : r * s = 1)
include hr

theorem left_unit_column (u : Matrix X A K) :
    perm K (Equiv.punitProd X).symm * u =
      (r ⊗ₖ u) * ((s ⊗ₖ (1 : Matrix A A K)) * perm K (Equiv.punitProd A).symm) := by
  rw [← Matrix.mul_assoc,← mul_kronecker_mul,hr,Matrix.mul_one]
  ext ⟨x,i⟩ j
  rw [perm_mul,mul_perm]
  simp

theorem right_unit_column (u : Matrix X A K) :
    perm K (Equiv.prodPUnit X).symm * u =
      (u ⊗ₖ r) * (((1 : Matrix A A K) ⊗ₖ s) * perm K (Equiv.prodPUnit A).symm) := by
  rw [← Matrix.mul_assoc,← mul_kronecker_mul,hr,Matrix.mul_one]
  ext ⟨i,x⟩ j
  rw [perm_mul,mul_perm]
  simp

theorem left_unit_row (v : Matrix A X K) :
    v * perm K (Equiv.punitProd X) =
      perm K (Equiv.punitProd A) * (r ⊗ₖ (1 : Matrix A A K)) * (s ⊗ₖ v) := by
  rw [Matrix.mul_assoc,← mul_kronecker_mul,hr,Matrix.one_mul]
  ext j ⟨x,i⟩
  rw [mul_perm,perm_mul]
  simp

theorem right_unit_row (v : Matrix A X K) :
    v * perm K (Equiv.prodPUnit X) =
      perm K (Equiv.prodPUnit A) * ((1 : Matrix A A K) ⊗ₖ r) * (v ⊗ₖ s) := by
  rw [Matrix.mul_assoc,← mul_kronecker_mul,hr,Matrix.one_mul]
  ext j ⟨i,x⟩
  rw [mul_perm,perm_mul]
  simp

end LeanK6.Tree
