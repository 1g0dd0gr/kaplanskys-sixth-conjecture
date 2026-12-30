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

public import LeanK6.ColoredSpheres.RibbonOperators.Cross
public import LeanK6.Algebra.Antipode.AntipodeCoproduct

@[expose] public section

/-! # Inverse R-matrix and simultaneous antipode invariance -/
noncomputable section
open LeanK6.RegularTrace
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace Crossing
variable (T : Crossing k J)
local notation "S" => antipode k (A:=J)

def invRaw : J ⊗[k] J := ∑ i, S (T.l i) ⊗ₜ[k] T.r i

private theorem unitL :
    (∑ i, algebraMap k J (counit (R:=k) (T.l i)) ⊗ₜ[k] T.r i) = 1 := by
  simp only [Algebra.algebraMap_eq_smul_one,TensorProduct.smul_tmul,
    ← TensorProduct.tmul_sum,T.counit_l,Algebra.TensorProduct.one_def]

theorem inv_mul : T.invRaw * T.raw = 1 := by
  let f := (LinearMap.mul' k J).comp ((S).rTensor J)
  have h := congrArg (f.rTensor J) T.hex_l
  simp only [f,map_sum,LinearMap.rTensor_tmul,LinearMap.comp_apply,LinearMap.mul'_apply,
    mul_antipode_rTensor_comul_apply] at h
  rw [← T.unitL, h]
  unfold invRaw raw
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,Algebra.TensorProduct.tmul_mul_tmul]

theorem mul_inv : T.raw * T.invRaw = 1 := by
  let f := (LinearMap.mul' k J).comp ((S).lTensor J)
  have h := congrArg (f.rTensor J) T.hex_l
  simp only [f,map_sum,LinearMap.rTensor_tmul,LinearMap.lTensor_tmul,LinearMap.comp_apply,
    LinearMap.mul'_apply,mul_antipode_lTensor_comul_apply] at h
  rw [← T.unitL, h]
  unfold invRaw raw
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,Algebra.TensorProduct.tmul_mul_tmul]

theorem inv_inter (g : J) :
    T.invRaw * TensorProduct.comm k J J (comul g) = comul g * T.invRaw := by
  calc
    _ = T.invRaw * (TensorProduct.comm k J J (comul g) * T.raw) * T.invRaw := by
      rw [mul_assoc,mul_assoc,T.mul_inv,mul_one]
    _ = _ := by rw [← T.inter_raw,← mul_assoc,T.inv_mul,one_mul]

theorem simultaneous : (∑ i, S (T.l i) ⊗ₜ[k] S (T.r i)) = T.raw := by
  let f := (LinearMap.mul' k J).comp ((S).rTensor J)
  have h := congrArg (TensorProduct.map S f) T.hex_r
  simp only [f,map_sum,TensorProduct.map_tmul,LinearMap.rTensor_tmul,
    LinearMap.comp_apply,LinearMap.mul'_apply,mul_antipode_rTensor_comul_apply,
    antipode_product k] at h
  have he : (∑ i, S (T.l i) ⊗ₜ[k] S (T.r i)) * T.invRaw = 1 := by
    unfold invRaw
    rw [Finset.mul_sum]
    simp only [Finset.sum_mul,Algebra.TensorProduct.tmul_mul_tmul]
    rw [← h]
    simp only [Algebra.algebraMap_eq_smul_one,← TensorProduct.smul_tmul,
      ← TensorProduct.sum_tmul,← map_smul,← map_sum,T.counit_r,antipode_one,
      Algebra.TensorProduct.one_def]
  calc
    _ = ((∑ i, S (T.l i) ⊗ₜ[k] S (T.r i)) * T.invRaw) * T.raw := by
      rw [mul_assoc,T.inv_mul,mul_one]
    _ = T.raw := by rw [he,one_mul]

theorem inv_right (hs : Function.Involutive S) :
    (∑ i, T.l i ⊗ₜ[k] S (T.r i)) = T.invRaw := by
  have h := congrArg ((S).rTensor J) T.simultaneous
  simpa only [invRaw,raw,map_sum,LinearMap.rTensor_tmul,hs _] using h

end Crossing

end LeanK6.ColoredSpheres.Braid

