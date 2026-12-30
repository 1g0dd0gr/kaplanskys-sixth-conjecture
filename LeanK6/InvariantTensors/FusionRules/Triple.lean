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

public import LeanK6.InvariantTensors.FusionRules.Trace

/-! # Trace on the third tensor factor and an insertion at the last vertex -/
@[expose] public section
noncomputable section
namespace LeanK6.Fusion
open Matrix
open scoped Kronecker

variable {A B C D k : Type*} [Field k]

def leftBracket (M : Matrix (A × B × C) (A × B × C) k) :=
  M.submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C)

def third [Fintype C] (M : Matrix (A × B × C) (A × B × C) k) :=
  second (leftBracket M)

theorem third_apply [Fintype C] (M : Matrix (A × B × C) (A × B × C) k)
    (i j : A) (v w : B) :
    third M (i,v) (j,w) = ∑ t, M (i,v,t) (j,w,t) := rfl

theorem third_add [Fintype C] (M N : Matrix (A × B × C) (A × B × C) k) :
    third (M + N) = third M + third N := by
  ext ⟨i,v⟩ ⟨j,w⟩
  simp only [third_apply,Matrix.add_apply,Finset.sum_add_distrib]

theorem third_sum [Fintype C] {I : Type*} (s : Finset I)
    (M : I → Matrix (A × B × C) (A × B × C) k) :
    third (∑ i ∈ s, M i) = ∑ i ∈ s, third (M i) := by
  ext ⟨i,v⟩ ⟨j,w⟩
  simp only [third_apply,Matrix.sum_apply]
  rw [Finset.sum_comm]

theorem third_kronecker [Fintype C] (M : Matrix A A k) (N : Matrix (B × C) (B × C) k) :
    third (M ⊗ₖ N) = M ⊗ₖ second N := by
  ext ⟨i,v⟩ ⟨j,w⟩
  simp only [third_apply,second,of_apply,kronecker_apply,Finset.mul_sum]

theorem kronecker_sum_left {I : Type*} (s : Finset I) (M : I → Matrix A B k) (N : Matrix C D k) :
    (∑ i ∈ s, M i) ⊗ₖ N = ∑ i ∈ s, M i ⊗ₖ N := by
  ext ⟨i,v⟩ ⟨j,w⟩
  simp only [Matrix.sum_apply,kronecker_apply,Finset.sum_mul]

theorem kronecker_sum_right {I : Type*} (s : Finset I) (M : Matrix A B k) (N : I → Matrix C D k) :
    M ⊗ₖ (∑ i ∈ s, N i) = ∑ i ∈ s, M ⊗ₖ N i := by
  ext ⟨i,v⟩ ⟨j,w⟩
  simp only [Matrix.sum_apply,kronecker_apply,Finset.mul_sum]

def insert [Fintype A] [DecidableEq A] [Fintype D]
    (U : Matrix (B × C) D k) (P : Matrix D (B × C) k)
    (Y : Matrix (A × D) (A × D) k) :=
  ((1 : Matrix A A k) ⊗ₖ U) * Y * ((1 : Matrix A A k) ⊗ₖ P)

theorem insert_apply [Fintype A] [DecidableEq A] [Fintype D]
    (U : Matrix (B × C) D k) (P : Matrix D (B × C) k)
    (Y : Matrix (A × D) (A × D) k) (i j : A) (v w : B) (t : C) :
    insert U P Y (i,v,t) (j,w,t) =
      ∑ b, ∑ a, U (v,t) a * P b (w,t) * Y (i,a) (j,b) := by
  unfold insert
  simp only [Matrix.mul_apply,Fintype.sum_prod_type_right,kronecker_apply,Matrix.one_apply,
    ite_mul,one_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => mul_right_comm _ _ _

end LeanK6.Fusion
