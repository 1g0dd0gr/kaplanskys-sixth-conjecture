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

/-! # Cups and caps tested against a pair of matrix components -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.Power.Half LeanK6.Power.Half.Double Matrix
open scoped Kronecker

variable {K A B X : Type} [Field K] [Fintype A] [DecidableEq A]
    [Fintype X] [DecidableEq X]

theorem cup_pair (r : Matrix A X K) (s : Matrix B X K) :
    (r ⊗ₖ s) * Duality.cup K X =
      ((1 : Matrix A A K) ⊗ₖ (s * rᵀ)) * Duality.cup K A := by
  ext ⟨i,j⟩ l
  simp [Matrix.mul_apply,Matrix.one_apply,Duality.cup,Duality.cap,Fintype.sum_prod_type,mul_comm]

theorem cup_opposite (r : Matrix A X K) (s : Matrix B X K) :
    (s ⊗ₖ r) * Duality.cup K X =
      ((s * rᵀ) ⊗ₖ (1 : Matrix A A K)) * Duality.cup K A := by
  ext ⟨j,i⟩ l
  simp [Matrix.mul_apply,Matrix.one_apply,Duality.cup,Duality.cap,Fintype.sum_prod_type,mul_comm]

theorem cap_pair (r : Matrix X A K) (s : Matrix X B K) :
    Duality.cap K X * (r ⊗ₖ s) =
      Duality.cap K A * ((1 : Matrix A A K) ⊗ₖ (rᵀ * s)) := by
  ext l ⟨i,j⟩
  simp [Matrix.mul_apply,Matrix.one_apply,Duality.cap,Fintype.sum_prod_type,mul_comm]

theorem cap_opposite (r : Matrix X A K) (s : Matrix X B K) :
    Duality.cap K X * (s ⊗ₖ r) =
      Duality.cap K A * ((rᵀ * s) ⊗ₖ (1 : Matrix A A K)) := by
  ext l ⟨j,i⟩
  simp [Matrix.mul_apply,Matrix.one_apply,Duality.cap,Fintype.sum_prod_type,mul_comm]

end LeanK6.Tree
