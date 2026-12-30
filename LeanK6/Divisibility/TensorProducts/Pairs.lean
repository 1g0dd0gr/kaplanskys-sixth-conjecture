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

public import LeanK6.Divisibility.TensorProducts.Turn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Pairings on column and row blocks before the monoidal interchange. -/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.Power.Half LeanK6.Power.Half.Double Matrix
open scoped Kronecker

variable {K X Y V : Type} [Field K] [Fintype V] [DecidableEq V]
    (A : Matrix X V K) (B : Matrix V Y K)

def pairing {X Y : Type} (M : Matrix X Y K) : Matrix Unit (X × Y) K :=
  Matrix.of fun _ x => M x.1 x.2

theorem capL : Duality.cap K V * (Aᵀ ⊗ₖ B) = pairing (A*B) := by
  ext a b
  simp [Duality.cap,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    Matrix.kroneckerMap_apply,ite_mul,pairing]

theorem capR : Duality.cap K V * (B ⊗ₖ Aᵀ) = pairing (A*B)ᵀ := by
  ext a b
  simp [Duality.cap,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    Matrix.kroneckerMap_apply,pairing,mul_comm]

theorem cupL : (Bᵀ ⊗ₖ A) * Duality.cup K V = (pairing (A*B)ᵀ)ᵀ := by
  have h := congrArg Matrix.transpose (capR A B)
  rw [Matrix.transpose_mul] at h
  exact h

theorem cupR : (A ⊗ₖ Bᵀ) * Duality.cup K V = (pairing (A*B))ᵀ := by
  have h := congrArg Matrix.transpose (capL A B)
  rw [Matrix.transpose_mul] at h
  exact h

theorem pairing_zero (X Y : Type) : pairing (0 : Matrix X Y K) = 0 := rfl
theorem pairing_one (K X : Type) [Field K] [DecidableEq X] :
    pairing (1 : Matrix X X K) = Duality.cap K X := rfl

end LeanK6.TraceBounds.External
