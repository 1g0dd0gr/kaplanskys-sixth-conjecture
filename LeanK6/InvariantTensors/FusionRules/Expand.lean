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

/-! # Inserting an arbitrary trivalent matrix and taking its partial trace -/
@[expose] public section
noncomputable section
namespace LeanK6.Fusion.Trivalent
open LeanK6.Rigidity Matrix

variable {S k : Type} [Fintype S] [DecidableEq S] {F : Rules S} {V : S → Type}
    [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] [Field k] (T : Trivalent F V k)

def expand (X : Blocks F.n k) (a b : S) : Matrix (V a × V b) (V a × V b) k :=
  ∑ c, ∑ i, ∑ j, X (a,b,c) i j • (T.u a b c i * T.p a b c j)

theorem expand_u (X : Blocks F.n k) (a b c : S) (r : Fin (F.n (a,b,c))) :
    T.expand X a b * T.u a b c r =
      ∑ i, X (a,b,c) i r • T.u a b c i := by
  unfold expand
  rw [Matrix.sum_mul,Finset.sum_eq_single c]
  · simp only [Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_assoc,T.dual]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single r]
    · rw [ite_eq_left rfl,Matrix.mul_one]
    · intro j _ hj
      rw [ite_eq_right hj,Matrix.mul_zero,smul_zero]
    · simp
  · intro d _ hd
    simp only [Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_assoc,T.disjoint a b d c hd,
      Matrix.mul_zero,smul_zero,Finset.sum_const_zero]
  · simp

variable [CharZero k]

theorem expand_second (X : Blocks F.n k) (a b : S) :
    second (T.expand X a b) =
      (∑ c, (F.d c : k) * (X (a,b,c)).trace / F.d a) • (1 : Matrix (V a) (V a) k) := by
  simp only [expand,second_sum,second_smul,T.right_trace,smul_smul,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro c _
  simp only [trace,diag_apply,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl,← mul_assoc,mul_comm (X (a,b,c) i i)]
  · intro j _ h
    rw [ite_eq_right (Ne.symm h),mul_zero,zero_smul]
  · simp

theorem average_second (X : Blocks F.n k) (a : S) :
    (∑ b, (F.d b : k) • second (T.expand X a b)) =
      (F.avg X a / F.d a) • (1 : Matrix (V a) (V a) k) := by
  simp only [T.expand_second,smul_smul,Rules.avg,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum,Finset.sum_smul,
    Finset.smul_sum,mul_assoc]

end LeanK6.Fusion.Trivalent
