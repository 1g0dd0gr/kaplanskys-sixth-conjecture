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

/-! # Change of basis for a family of inclusion and projection matrices -/
@[expose] public section
noncomputable section
namespace LeanK6.Fusion
open Matrix

variable {I J W V B k : Type*} [Field k] [Fintype I] [Fintype J]

def cols (X : Matrix I J k) (U : I → Matrix W V k) (j : J) : Matrix W V k :=
  ∑ i, X i j • U i

def rows (X : Matrix I J k) (P : J → Matrix W V k) (i : I) : Matrix W V k :=
  ∑ j, X i j • P j

theorem cols_cols {L : Type*} (X : Matrix I J k) (Y : Matrix J L k)
    (U : I → Matrix W V k) : cols Y (cols X U) = cols (X * Y) U := by
  funext i
  simp only [cols,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem cols_one [DecidableEq I] (U : I → Matrix W V k) :
    cols (1 : Matrix I I k) U = U := by
  funext i
  simp [cols,Matrix.one_apply,ite_smul]

theorem cols_resolution [DecidableEq I] [Fintype V] (X Y : Matrix I I k)
    (hi : X * Y = 1) (U : I → Matrix W V k) (P : I → Matrix V W k) :
    (∑ i, cols X U i * rows Y P i) = ∑ i, U i * P i := by
  calc
    _ = ∑ j, cols Y (cols X U) j * P j := by
      simp only [rows,Matrix.mul_sum,Matrix.mul_smul]
      rw [Finset.sum_comm]
      simp only [cols,Matrix.sum_mul,Matrix.smul_mul]
    _ = _ := by rw [cols_cols,hi,cols_one]

variable [Fintype W]

theorem rows_cols [DecidableEq V] (X : Matrix I I k) (Y : Matrix J J k)
    (P : I → Matrix V W k) (U : J → Matrix W V k) (M : Matrix I J k)
    (h : ∀ i j, P i * U j = M i j • 1) (r : I) (s : J) :
    rows X P r * cols Y U s = (X * M * Y) r s • 1 := by
  simp only [rows,cols,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
    h,smul_smul,Matrix.mul_apply,Finset.sum_mul,Finset.smul_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ring

theorem rows_cols_dual [DecidableEq V] [DecidableEq I] (X Y : Matrix I I k)
    (hi : X * Y = 1) (P : I → Matrix V W k) (U : I → Matrix W V k)
    (h : ∀ i j, P i * U j = if i = j then 1 else 0) (r s : I) :
    rows X P r * cols Y U s = if r = s then 1 else 0 := by
  rw [rows_cols X Y P U 1,Matrix.mul_one,hi,Matrix.one_apply]
  · split <;> simp
  · intro i j
    rw [h,Matrix.one_apply]
    split <;> simp

theorem rows_cols_disjoint (X : Matrix I I k) (Y : Matrix J J k)
    (P : I → Matrix V W k) (U : J → Matrix W B k)
    (h : ∀ i j, P i * U j = 0) (r : I) (s : J) :
    rows X P r * cols Y U s = 0 := by
  simp only [rows,cols,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
    h,smul_zero,Finset.sum_const_zero]

end LeanK6.Fusion
