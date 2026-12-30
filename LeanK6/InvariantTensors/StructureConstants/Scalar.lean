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

public import LeanK6.InvariantTensors.InfinitesimalRigidity.Scale

/-! # Simple scalar changes of identification on arbitrary words -/
@[expose] public section
noncomputable section
namespace LeanK6.Rigidity.Rules
open LeanK6.IntegralTensors.Orbit

variable {S J k : Type} [Fintype S] [Field k] (F : Rules S)

def factor (z : S → kˣ) (w : List (Label S)) : kˣ := ∏ i, ratio z (w.get i)

@[simp] theorem factor_nil (z : S → kˣ) : factor z [] = 1 := by
  simp [factor]

@[simp] theorem factor_cons (z : S → kˣ) (l : Label S) (w : List (Label S)) :
    factor z (l :: w) = ratio z l * factor z w := by
  unfold factor
  change (∏ i : Fin (w.length + 1), ratio z ((l :: w).get i)) = _
  rw [Fin.prod_univ_succ]
  rfl

theorem scalar_word (z : S → kˣ) (w : List (Label S)) :
    wordAction F.n w (fun l => matrixAt F.n (F.scalar z) l true) =
      (factor z w : k) • 1 := by
  rw [← wordAction_one F.n w]
  ext i j
  simp only [wordAction,matrixAt,Matrix.of_apply,scalar,ite_true,
    Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,factor,Units.coe_prod]

theorem scalar_word_inv (z : S → kˣ) (w : List (Label S)) :
    wordAction F.n w (fun l => matrixAt F.n (F.scalar z) l false) =
      (↑((factor z w)⁻¹) : k) • 1 := by
  rw [← wordAction_one F.n w]
  ext i j
  simp only [wordAction,matrixAt,Matrix.of_apply,scalar,Bool.false_eq_true,ite_false,
    Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,factor,
    Finset.prod_inv_distrib,Units.coe_prod,Units.val_inv_eq_inv_val]

variable (s t : J → List (Label S)) (x : Coefficient F.n s t → k)

theorem scalar_layer (z : S → kˣ) (j : J) :
    layer F.n s t (transformed F.n s t x (F.scalar z)) j =
      (↑(factor z (t j) / factor z (s j)) : k) • layer F.n s t x j := by
  rw [transformed_layer,F.scalar_word,F.scalar_word_inv,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_one,smul_smul,div_eq_mul_inv,Units.val_mul,mul_comm]

theorem scalar_fixed (z : S → kˣ) (h : ∀ j, factor z (t j) = factor z (s j)) :
    transformed F.n s t x (F.scalar z) = x := by
  funext ⟨j,i,r⟩
  have he := F.scalar_layer s t x z j
  rw [h,div_self',Units.val_one,one_smul] at he
  exact congrArg (fun M => M i r) he

theorem factor_eq (z : S → kˣ) (h : transformed F.n s t x (F.scalar z) = x)
    (j : J) (hj : layer F.n s t x j ≠ 0) : factor z (t j) = factor z (s j) := by
  have he := F.scalar_layer s t x z j
  rw [h] at he
  have hu : (↑(factor z (t j) / factor z (s j)) : k) = 1 := by
    apply smul_left_injective k hj
    exact he.symm.trans (one_smul _ _).symm
  exact div_eq_one.mp (Units.ext hu)

end LeanK6.Rigidity.Rules
