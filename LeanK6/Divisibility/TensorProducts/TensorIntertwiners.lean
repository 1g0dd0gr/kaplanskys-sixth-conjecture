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

public import LeanK6.Divisibility.TensorProducts.TensorHomCoordinates

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open scoped Kronecker
namespace LeanK6.TensorHomCoordinates
variable {K : Type*} [Field K] {V W X Y : Type*}
    [Fintype V] [Fintype W] [Fintype X] [Fintype Y]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] [DecidableEq Y]
variable (F : Matrix (W × Y) (V × X) K)

omit [Fintype W] [Fintype Y] [DecidableEq V] [DecidableEq W] [DecidableEq Y] in
theorem leftSlice_mul (a : Matrix V V K) (y : Y) (x : X) :
    leftSlice (F * (a ⊗ₖ (1 : Matrix X X K))) y x = leftSlice F y x * a := by
  ext w v
  simp [leftSlice,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.one_apply,mul_ite]

omit [Fintype V] [Fintype X] [DecidableEq V] [DecidableEq W] [DecidableEq X] in
theorem mul_leftSlice (a : Matrix W W K) (y : Y) (x : X) :
    leftSlice ((a ⊗ₖ (1 : Matrix Y Y K)) * F) y x = a * leftSlice F y x := by
  ext w v
  simp [leftSlice,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.one_apply,mul_ite,ite_mul]

omit [Fintype W] [Fintype Y] [DecidableEq W] [DecidableEq X] [DecidableEq Y] in
theorem rightSlice_mul (a : Matrix X X K) (w : W) (v : V) :
    rightSlice (F * ((1 : Matrix V V K) ⊗ₖ a)) w v = rightSlice F w v * a := by
  ext y x
  simp [rightSlice,Matrix.mul_apply,Fintype.sum_prod_type_right,
    Matrix.one_apply,mul_ite,ite_mul]

omit [Fintype V] [Fintype X] [DecidableEq V] [DecidableEq X] [DecidableEq Y] in
theorem mul_rightSlice (a : Matrix Y Y K) (w : W) (v : V) :
    rightSlice (((1 : Matrix W W K) ⊗ₖ a) * F) w v = a * rightSlice F w v := by
  ext y x
  simp [rightSlice,Matrix.mul_apply,Fintype.sum_prod_type_right,
    Matrix.one_apply,ite_mul]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem intertwines_iff
    (A : ι → Matrix V V K) (C : ι → Matrix W W K)
    (B : κ → Matrix X X K) (D : κ → Matrix Y Y K)
    (u : ι → K) (v : κ → K)
    (hA : ∑ i, u i • A i = 1) (hC : ∑ i, u i • C i = 1)
    (hB : ∑ j, v j • B j = 1) (hD : ∑ j, v j • D j = 1) :
    (∀ i j, F * (A i ⊗ₖ B j) = (C i ⊗ₖ D j) * F) ↔
      (∀ y x i, leftSlice F y x * A i = C i * leftSlice F y x) ∧
      (∀ w x j, rightSlice F w x * B j = D j * rightSlice F w x) := by
  constructor
  · intro h
    constructor
    · intro y x i
      have he : F * (A i ⊗ₖ (∑ j, v j • B j)) =
          (C i ⊗ₖ (∑ j, v j • D j)) * F := by
        change F * Matrix.kroneckerBilinear (R := K) (A i) (∑ j, v j • B j) =
          Matrix.kroneckerBilinear (R := K) (C i) (∑ j, v j • D j) * F
        simp only [map_sum,map_smul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,
          Matrix.smul_mul]
        exact Finset.sum_congr rfl (fun k _ => congrArg (v k • ·) (h i k))
      rw [hB,hD] at he
      simpa only [leftSlice_mul,mul_leftSlice] using congrArg (fun Q => leftSlice Q y x) he
    · intro w x j
      have he : F * ((∑ i, u i • A i) ⊗ₖ B j) =
          ((∑ i, u i • C i) ⊗ₖ D j) * F := by
        change F * (Matrix.kroneckerBilinear (R := K)).flip (B j) (∑ i, u i • A i) =
          (Matrix.kroneckerBilinear (R := K)).flip (D j) (∑ i, u i • C i) * F
        simp only [map_sum,map_smul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,
          Matrix.smul_mul,LinearMap.flip_apply]
        exact Finset.sum_congr rfl (fun k _ => congrArg (u k • ·) (h k j))
      rw [hA,hC] at he
      simpa only [rightSlice_mul,mul_rightSlice] using congrArg (fun Q => rightSlice Q w x) he
  · rintro ⟨hL,hR⟩ i j
    have h₁ : F * (A i ⊗ₖ (1 : Matrix X X K)) = (C i ⊗ₖ (1 : Matrix Y Y K)) * F := by
      ext ⟨w,y⟩ ⟨v,x⟩
      have h := congrFun (congrFun (hL y x i) w) v
      rw [←leftSlice_mul,←mul_leftSlice] at h
      exact h
    have h₂ : F * ((1 : Matrix V V K) ⊗ₖ B j) = ((1 : Matrix W W K) ⊗ₖ D j) * F := by
      ext ⟨w,y⟩ ⟨v,x⟩
      have h := congrFun (congrFun (hR w v j) y) x
      rw [←rightSlice_mul,←mul_rightSlice] at h
      exact h
    have ev : (A i ⊗ₖ (1 : Matrix X X K)) * ((1 : Matrix V V K) ⊗ₖ B j) = A i ⊗ₖ B j := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have ew : (C i ⊗ₖ (1 : Matrix Y Y K)) * ((1 : Matrix W W K) ⊗ₖ D j) = C i ⊗ₖ D j := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [← ev, ← ew, ← Matrix.mul_assoc, h₁, Matrix.mul_assoc, h₂, ← Matrix.mul_assoc]


end LeanK6.TensorHomCoordinates
