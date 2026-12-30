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

public import LeanK6.TensorNorms.SimpleObjects.Family
public import LeanK6.InvariantTensors.FusionRules.Trace

/-! # The ordinary partial traces obtained from the two ordered cups and caps -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.Fusion Matrix
open scoped Kronecker

variable {K A B C : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem perm_mul (e : A ≃ B) (M : Matrix A C K) (i : B) (j : C) :
    (perm K e * M) i j = M (e.symm i) j := by
  simp [Matrix.mul_apply,perm,← Equiv.symm_apply_eq e]

theorem mul_perm (e : A ≃ B) (M : Matrix C B K) (i : C) (j : A) :
    (M * perm K e) i j = M i (e j) := by
  simp [Matrix.mul_apply,perm]

theorem mul_perm_mat (e : A ≃ B) (M : Matrix C B K) :
    M * perm K e = M.submatrix id e := Matrix.ext fun i j => mul_perm e M i j

theorem perm_mul_mat (e : A ≃ B) (M : Matrix A C K) :
    perm K e * M = M.submatrix e.symm id := Matrix.ext fun i j => perm_mul e M i j

theorem perm_symm (K : Type) [Field K] (e : A ≃ B) : perm K e.symm * perm K e = 1 := by
  ext i j
  rw [mul_perm]
  simp [perm,Matrix.one_apply]

variable (K A C)

def openLeft : Matrix (C × C × A) A K :=
  perm K (Equiv.prodAssoc C C A) * (Duality.cup K C ⊗ₖ (1 : Matrix A A K)) *
    perm K (Equiv.punitProd A).symm

def closeLeft : Matrix A (C × C × A) K :=
  perm K (Equiv.punitProd A) * (Duality.cap K C ⊗ₖ (1 : Matrix A A K)) *
    perm K (Equiv.prodAssoc C C A).symm

def openRight : Matrix ((A × C) × C) A K :=
  perm K (Equiv.prodAssoc A C C).symm * ((1 : Matrix A A K) ⊗ₖ Duality.cup K C) *
    perm K (Equiv.prodPUnit A).symm

def closeRight : Matrix A ((A × C) × C) K :=
  perm K (Equiv.prodPUnit A) * ((1 : Matrix A A K) ⊗ₖ Duality.cap K C) *
    perm K (Equiv.prodAssoc A C C)

variable {K A C}

theorem openLeft_apply (i j : C) (u v : A) :
    openLeft K A C (i,j,u) v = (1 : Matrix C C K) i j * (1 : Matrix A A K) u v := by
  rw [openLeft,mul_perm,perm_mul]
  rfl

theorem closeLeft_apply (i j : C) (u v : A) :
    closeLeft K A C u (i,j,v) = (1 : Matrix C C K) i j * (1 : Matrix A A K) u v := by
  rw [closeLeft,mul_perm,perm_mul]
  rfl

theorem openRight_apply (u v : A) (i j : C) :
    openRight K A C ((u,i),j) v = (1 : Matrix A A K) u v * (1 : Matrix C C K) i j := by
  rw [openRight,mul_perm,perm_mul]
  rfl

theorem closeRight_apply (u v : A) (i j : C) :
    closeRight K A C u ((v,i),j) = (1 : Matrix A A K) u v * (1 : Matrix C C K) i j := by
  rw [closeRight,mul_perm,perm_mul]
  rfl

theorem left_trace (M : Matrix (C × A) (C × B) K) :
    closeLeft K A C * ((1 : Matrix C C K) ⊗ₖ M) * openLeft K B C = first M := by
  ext i j
  simp [Matrix.mul_apply,Fintype.sum_prod_type,closeLeft_apply,openLeft_apply,
    Matrix.one_apply,first]

theorem right_trace (M : Matrix (A × C) (B × C) K) :
    closeRight K A C * (M ⊗ₖ (1 : Matrix C C K)) * openRight K B C = second M := by
  ext i j
  simp [Matrix.mul_apply,Fintype.sum_prod_type,closeRight_apply,openRight_apply,
    Matrix.one_apply,second]

end LeanK6.Simple
