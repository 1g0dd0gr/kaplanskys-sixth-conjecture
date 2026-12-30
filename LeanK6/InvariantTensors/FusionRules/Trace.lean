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

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import Mathlib.Tactic.FieldSimp

/-! # Partial traces in finite-dimensional vector spaces -/
@[expose] public section
noncomputable section
namespace LeanK6.Fusion

open Matrix
open scoped Kronecker

variable {k A B C D : Type*} [Field k] [Fintype A] [Fintype B] [Fintype C] [Fintype D]

def second (M : Matrix (A × C) (B × C) k) : Matrix A B k :=
  Matrix.of fun i j => ∑ z, M (i,z) (j,z)

def first (M : Matrix (C × A) (C × B) k) : Matrix A B k :=
  Matrix.of fun i j => ∑ z, M (z,i) (z,j)

theorem trace_second (M : Matrix (A × C) (A × C) k) : (second M).trace = M.trace := by
  simp only [trace,diag_apply,second,of_apply,Fintype.sum_prod_type]

theorem trace_first (M : Matrix (C × A) (C × A) k) : (first M).trace = M.trace := by
  simp only [trace,diag_apply,first,of_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem second_add (M N : Matrix (A × C) (B × C) k) :
    second (M + N) = second M + second N := by
  ext i j
  simp only [second,of_apply,Matrix.add_apply,Finset.sum_add_distrib]

theorem second_smul (z : k) (M : Matrix (A × C) (B × C) k) :
    second (z • M) = z • second M := by
  ext i j
  simp only [second,of_apply,Matrix.smul_apply,Finset.smul_sum]

theorem second_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix (A × C) (B × C) k) :
    second (∑ i ∈ s, M i) = ∑ i ∈ s, second (M i) := by
  ext i j
  simp only [second,of_apply,Matrix.sum_apply]
  rw [Finset.sum_comm]

theorem second_left [DecidableEq C] (M : Matrix (A × C) (B × C) k)
    (f : Matrix D A k) : second ((f ⊗ₖ (1 : Matrix C C k)) * M) = f * second M := by
  ext i j
  simp only [second,of_apply,Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,
    Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem second_right [DecidableEq C] (M : Matrix (A × C) (B × C) k)
    (f : Matrix B D k) : second (M * (f ⊗ₖ (1 : Matrix C C k))) = second M * f := by
  ext i j
  simp only [second,of_apply,Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,
    Matrix.one_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem scalar_of_trace [DecidableEq A] (M : Matrix A A k)
    (h : ∃ z : k, M = z • 1) (hne : (Fintype.card A : k) ≠ 0) :
    M = (M.trace / Fintype.card A) • 1 := by
  obtain ⟨z,rfl⟩ := h
  rw [trace_smul,trace_one,smul_eq_mul,mul_div_cancel_right₀ _ hne]

end LeanK6.Fusion
