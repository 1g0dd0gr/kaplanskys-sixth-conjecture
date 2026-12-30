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
public import LeanK6.Divisibility.TensorProducts.Turn

/-! # A duality contraction, including the two unit identifications -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.Simple Matrix
open scoped Kronecker

variable {K A B C : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]

def slide (f : Matrix (A × B) Unit K) (g : Matrix Unit (B × C) K) : Matrix A C K :=
  perm K (Equiv.prodPUnit A) *
    (((1 : Matrix A A K) ⊗ₖ g) *
      (perm K (Equiv.prodAssoc A B C) *
        ((f ⊗ₖ (1 : Matrix C C K)) * perm K (Equiv.punitProd C).symm)))

theorem slide_entry (f : Matrix (A × B) Unit K) (g : Matrix Unit (B × C) K) (i : A) (j : C) :
    slide f g i j = ∑ b, f (i,b) () * g () (b,j) := by
  rw [slide,perm_mul_entry,Matrix.mul_apply]
  simp only [perm_mul_entry,mul_perm_entry]
  simp [Matrix.one_apply,Fintype.sum_prod_type,mul_comm]

theorem slide_pivot (K A : Type) [Field K] [Fintype A] [DecidableEq A] :
    slide (Duality.cup K A) (Duality.cap K A) = 1 := by
  ext i j
  rw [slide_entry]
  simp [Duality.cup,Duality.cap,Matrix.one_apply]

theorem slide_unit (K : Type) [Field K] :
    slide (perm K (Equiv.punitProd Unit).symm) (Duality.cap K Unit) = 1 := by
  ext i j
  rw [slide_entry]
  simp [perm,Duality.cap,Matrix.one_apply]

theorem slide_unit_inv (K : Type) [Field K] :
    slide (Duality.cup K Unit) (perm K (Equiv.punitProd Unit)) = 1 := by
  ext i j
  rw [slide_entry]
  simp [perm,Duality.cap,Duality.cup,Matrix.one_apply]

end LeanK6.Tree
