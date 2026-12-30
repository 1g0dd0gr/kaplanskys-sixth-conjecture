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

public import LeanK6.InvariantTensors.FusionRules.Trees
public import LeanK6.InvariantTensors.FusionRules.Channel
public import LeanK6.InvariantTensors.FusionRules.Regular

/-! # The two insertions in right tree coordinates -/
@[expose] public section
noncomputable section
namespace LeanK6.Fusion.Trivalent
open LeanK6.Rigidity Matrix
open scoped Kronecker

variable {S k : Type} [Fintype S] [DecidableEq S] {F : Rules S} {V : S → Type}
    [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] [Field k] (T : Trivalent F V k)

theorem first_insertion (X : Blocks F.n k) (a b c d f : S)
    (i : Fin (F.n (b,c,f))) (j : Fin (F.n (a,f,d))) :
    ((1 : Matrix (V a) (V a) k) ⊗ₖ T.expand X b c) * T.R a b c d ⟨f,i,j⟩ =
      ∑ r, X (b,c,f) r i • T.R a b c d ⟨f,r,j⟩ := by
  simp only [R]
  rw [← Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul,T.expand_u,
    kronecker_sum_right,Matrix.sum_mul]
  simp only [kronecker_smul,Matrix.smul_mul]

theorem contract_right (a b c d f : S) (i : Fin (F.n (b,c,f))) (j : Fin (F.n (a,f,d)))
    (l : Fin (F.n (b,c,f))) :
    ((1 : Matrix (V a) (V a) k) ⊗ₖ T.p b c f l) * T.R a b c d ⟨f,i,j⟩ =
    if l = i then T.u a f d j else 0 := by
  simp only [R]
  rw [← Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul,T.dual]
  split <;> simp

theorem contract_zero (a b c d f e : S) (h : e ≠ f) (i : Fin (F.n (b,c,f)))
    (j : Fin (F.n (a,f,d))) (l : Fin (F.n (b,c,e))) :
    ((1 : Matrix (V a) (V a) k) ⊗ₖ T.p b c e l) * T.R a b c d ⟨f,i,j⟩ = 0 := by
  simp only [R]
  rw [← Matrix.mul_assoc,← mul_kronecker_mul,T.disjoint _ _ _ _ h,kronecker_zero,Matrix.zero_mul]

theorem second_insertion (X : Blocks F.n k) (a b c d f : S)
    (i : Fin (F.n (b,c,f))) (j : Fin (F.n (a,f,d))) :
    (∑ e, T.nested a b c e (T.expand X a e)) * T.R a b c d ⟨f,i,j⟩ =
      ∑ s, X (a,f,d) s j • T.R a b c d ⟨f,i,s⟩ := by
  rw [Matrix.sum_mul,Finset.sum_eq_single f]
  · simp only [nested,Fusion.insert,Matrix.sum_mul,Matrix.mul_assoc,T.contract_right]
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl,T.expand_u,Matrix.mul_sum]
      simp only [R, Matrix.mul_smul]
    · intro l _ hl
      rw [ite_eq_right hl,Matrix.mul_zero,Matrix.mul_zero]
    · simp
  · intro e _ he
    simp only [nested,Fusion.insert,Matrix.sum_mul,Matrix.mul_assoc,T.contract_zero _ _ _ _ _ _ he,
      Matrix.mul_zero, Finset.sum_const_zero]
  · simp

theorem operation_R (X : Blocks F.n k) (a b c d : S) (l : F.Right a b c d) :
    T.operation X a b c * T.R a b c d l =
      ∑ r, F.rightDiff X a b c d r l • T.R a b c d r := by
  obtain ⟨f,i,j⟩ := l
  rw [operation,Matrix.add_mul,T.first_insertion,T.second_insertion,Rules.rightDiff,
    variation_apply]

end LeanK6.Fusion.Trivalent
