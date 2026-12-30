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

public import LeanK6.ColoredSpheres.RibbonOperators.Inverse

@[expose] public section

/-! # Reversing a quasitriangular structure for an involutive Hopf algebra -/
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

private theorem anti_delta (x : J) :
    TensorProduct.map S S (TensorProduct.comm k J J (comul x)) = comul (S x) := by
  rw [antipode_comul,← (ℛ k x).eq]
  simp only [map_sum,TensorProduct.comm_tmul,TensorProduct.map_tmul]

theorem reverse_left :
    (∑ i, comul (R:=k) (S (T.r i)) ⊗ₜ[k] T.l i) =
      ∑ i, ∑ j, (S (T.r i) ⊗ₜ[k] S (T.r j)) ⊗ₜ[k] (T.l i * T.l j) := by
  let f := (TensorProduct.map S S).comp (TensorProduct.comm k J J).toLinearMap
  have h := congrArg (fun z => f.rTensor J (TensorProduct.comm k J (J ⊗[k] J) z)) T.hex_r
  simpa only [f,map_sum,TensorProduct.comm_tmul,LinearMap.rTensor_tmul,LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap,anti_delta,TensorProduct.map_tmul] using h

theorem reverse_right :
    (∑ i, S (T.r i) ⊗ₜ[k] comul (R:=k) (T.l i)) =
      ∑ i, ∑ j, (S (T.r i) * S (T.r j)) ⊗ₜ[k] (T.l j ⊗ₜ[k] T.l i) := by
  have h := congrArg (fun z => (S).rTensor (J ⊗[k] J) (TensorProduct.comm k (J ⊗[k] J) J z)) T.hex_l
  conv_rhs => rw [Finset.sum_comm]
  simpa only [map_sum,TensorProduct.comm_tmul,LinearMap.rTensor_tmul,antipode_product k] using h

def reverse (hs : Function.Involutive S) : Crossing k J where
  n := T.n
  l := fun i => S (T.r i)
  r := T.l
  inter g := by
    let E := Algebra.TensorProduct.comm k J J
    have hi : E T.invRaw = ∑ i, S (T.r i) ⊗ₜ[k] T.l i := by
      rw [← T.inv_right hs,map_sum]; rfl
    have h := congrArg E (T.inv_inter g)
    rw [map_mul,map_mul,hi] at h
    have he : E (TensorProduct.comm k J J (comul g)) = comul g :=
      (TensorProduct.comm k J J).symm_apply_apply _
    rw [he] at h
    exact h
  hex_l := T.reverse_left
  hex_r := T.reverse_right
  counit_l := by simp only [counit_antipode,T.counit_r]
  counit_r := by simp only [← map_smul,← map_sum,T.counit_l,antipode_one]

theorem reverse_flip (hs : Function.Involutive S) : (T.reverse hs).flip = T.invRaw :=
  T.inv_right hs

theorem curl_reverse (hs : Function.Involutive S) :
    (T.reverse hs).curl = ∑ i, T.l i * T.r i := by
  simp only [curl,reverse,hs _] <;> rfl

end Crossing

end LeanK6.ColoredSpheres.Braid

