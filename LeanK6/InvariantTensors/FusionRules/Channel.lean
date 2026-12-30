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

public import LeanK6.InvariantTensors.FusionRules.Trivalent

/-! # Infinitesimal variation of a two-vertex channel -/
@[expose] public section
noncomputable section
namespace LeanK6.Fusion
open LeanK6.Rigidity Matrix
open scoped Kronecker

variable {I L k A B : Type*} [DecidableEq I] [Fintype I] [Field k]

theorem variation_apply (n : L → ℕ) (u v : I → L) (X : Blocks n k)
    (R : Branch n u v → Matrix A B k) (f : I) (i : Fin (n (u f))) (j : Fin (n (v f))) :
    (∑ l, variation n u v X l ⟨f,i,j⟩ • R l) =
      (∑ r, X (u f) r i • R ⟨f,r,j⟩) + ∑ s, X (v f) s j • R ⟨f,i,s⟩ := by
  unfold variation
  rw [Fintype.sum_sigma,Finset.sum_eq_single f]
  · simp only [Fintype.sum_prod_type,blockDiagonal'_apply_eq,Matrix.add_apply,
      kronecker_apply,Matrix.one_apply,add_smul,Finset.sum_add_distrib,
      mul_ite,ite_mul,mul_one,one_mul,mul_zero,zero_mul,ite_smul,zero_smul]
    congr 1
    · simp
    · rw [Finset.sum_comm]
      simp
  · intro e _ he
    simp only [blockDiagonal'_apply_ne _ _ _ he,zero_smul,Finset.sum_const_zero]
  · simp

theorem action_apply (n : L → ℕ) (u v : I → L) (X : Blocks n k)
    (R : Branch n u v → Matrix A B k) (f : I) (i : Fin (n (u f))) (j : Fin (n (v f))) :
    (∑ l, action n u v X l ⟨f,i,j⟩ • R l) =
      ∑ r, ∑ s, (X (u f) r i * X (v f) s j) • R ⟨f,r,s⟩ := by
  unfold action
  rw [Fintype.sum_sigma,Finset.sum_eq_single f]
  · simp only [Fintype.sum_prod_type,blockDiagonal'_apply_eq,kronecker_apply]
  · intro e _ he
    simp only [blockDiagonal'_apply_ne _ _ _ he,zero_smul,Finset.sum_const_zero]
  · simp

end LeanK6.Fusion
