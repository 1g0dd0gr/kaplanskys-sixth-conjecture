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

public import LeanK6.ColoredSpheres.RibbonOperators.Curl

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The balancing identity in the tensor-square algebra -/
noncomputable section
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

def twist : J := ∑ i, T.r i * T.l i

theorem curl_twist (hs : Function.Involutive S) : T.curl * T.twist = 1 := by
  rw [twist,← T.antipode_reverse_curl hs,T.curl_mul_reverse hs]

theorem twist_curl (hs : Function.Involutive S) : T.twist * T.curl = 1 := by
  rw [twist,← T.antipode_reverse_curl hs,T.reverse_mul_curl hs]

theorem twist_commute (hs : Function.Involutive S) (x : J) : Commute T.twist x := by
  change T.twist * x = x * T.twist
  calc
    _ = T.twist * (x * T.curl) * T.twist := by
      rw [mul_assoc,mul_assoc,T.curl_twist hs,mul_one]
    _ = _ := by rw [← (T.curl_commute hs x).eq,← mul_assoc,T.twist_curl hs,one_mul]

theorem left_mul (f : J ⊗[k] J →ₗ[k] J ⊗[k] J) (g : J →ₗ[k] J ⊗[k] J) :
    (∑ i, g (T.r i) * f (comul (T.l i))) =
      ∑ i, ∑ j, g (T.r i * T.r j) * f (T.l i ⊗ₜ[k] T.l j) := by
  have h := congrArg (fun z => LinearMap.mul' k (J ⊗[k] J)
    (TensorProduct.comm k _ _ (TensorProduct.map f g z))) T.hex_l
  simpa only [map_sum,TensorProduct.map_tmul,TensorProduct.comm_tmul,LinearMap.mul'_apply] using h

theorem right_mul (f : J →ₗ[k] J ⊗[k] J) :
    (∑ i, comul (R:=k) (T.r i) * f (T.l i)) =
      ∑ i, ∑ j, (T.r j ⊗ₜ[k] T.r i) * f (T.l i * T.l j) := by
  have h := congrArg (fun z => LinearMap.mul' k (J ⊗[k] J)
    (TensorProduct.comm k _ _ (f.rTensor (J ⊗[k] J) z))) T.hex_r
  simpa only [map_sum,LinearMap.rTensor_tmul,TensorProduct.comm_tmul,LinearMap.mul'_apply] using h

private theorem cap (x : J) :
    (∑ i, comul (R:=k) (T.r i) * (x ⊗ₜ[k] T.l i)) =
      ∑ j, (T.r j * x) ⊗ₜ[k] (T.twist * T.l j) := by
  have h := T.right_mul (TensorProduct.mk k J J x)
  conv_rhs at h => rw [Finset.sum_comm]
  simpa only [TensorProduct.mk_apply,Algebra.TensorProduct.tmul_mul_tmul,twist,Finset.sum_mul,
    TensorProduct.tmul_sum,mul_assoc] using h

private theorem down (x y : J) :
    (∑ i, comul (R:=k) (T.r i) * ((x * T.l i) ⊗ₜ[k] y)) =
      ∑ i, ∑ j, (T.r j * x * (T.l i * T.l j)) ⊗ₜ[k] (T.r i * y) := by
  have h := T.right_mul (((TensorProduct.mk k J J).flip y).comp (LinearMap.mulLeft k x))
  simpa only [TensorProduct.mk_apply,Algebra.TensorProduct.tmul_mul_tmul,
    LinearMap.comp_apply,LinearMap.flip_apply,LinearMap.mulLeft_apply,mul_assoc] using h

private theorem slide :
    (∑ i, ∑ j, ∑ l, (T.r j * T.r l * (T.l i * T.l j)) ⊗ₜ[k] (T.r i * T.l l)) =
    ∑ i, ∑ j, ∑ l, (T.r j * T.r l * (T.l l * T.l i)) ⊗ₜ[k] (T.l j * T.r i) := by
  let g := (TensorProduct.mk k J J).flip 1
  let f := LinearMap.mulLeft k T.raw
  let u := (LinearMap.mulRight k T.raw).comp (TensorProduct.comm k J J).toLinearMap
  have h := (T.left_mul f g).symm.trans ((Finset.sum_congr rfl
    (fun i _ => congrArg (fun z => g (T.r i) * z) (T.inter_raw (T.l i)))).trans (T.left_mul u g))
  simp only [f,u,g,LinearMap.mulLeft_apply,LinearMap.mulRight_apply,LinearMap.flip_apply,
    TensorProduct.mk_apply,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,TensorProduct.comm_tmul,
    raw,Finset.sum_mul,Finset.mul_sum,Algebra.TensorProduct.tmul_mul_tmul,one_mul] at h
  conv_lhs => rw [Finset.sum_comm]; enter [2,j]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]; enter [2,j]; rw [Finset.sum_comm]
  simpa only [mul_assoc] using h

theorem twist_comul (hs : Function.Involutive S) :
    comul (R:=k) T.twist = (T.twist ⊗ₜ[k] T.twist) * T.monodromy := by
  have h0 : comul (R:=k) T.twist =
      ∑ m, ∑ l, comul (R:=k) (T.r m) * ((T.r l * T.l m) ⊗ₜ[k] (T.twist * T.l l)) := by
    have h := T.left_mul LinearMap.id (comul (R:=k))
    simp only [LinearMap.id_apply,Bialgebra.comul_mul, mul_assoc] at h
    unfold twist
    rw [map_sum]
    simp only [Bialgebra.comul_mul]
    rw [h]
    exact Finset.sum_congr rfl fun m _ => by rw [← Finset.mul_sum,T.cap,Finset.mul_sum]; try rfl
  rw [h0,Finset.sum_comm]
  simp_rw [T.down]
  conv_lhs => enter [2,l,2,i,2,j]; rw [← mul_assoc (T.r i),← (T.twist_commute hs _).eq,mul_assoc T.twist]
  have e := congrArg (fun z => ((1:J) ⊗ₜ[k] T.twist) * z) T.slide
  simp only [Finset.mul_sum,Algebra.TensorProduct.tmul_mul_tmul,one_mul] at e
  conv_lhs => rw [Finset.sum_comm]; enter [2,i]; rw [Finset.sum_comm]
  rw [e,T.monodromy_sum]
  simp only [Finset.mul_sum,Algebra.TensorProduct.tmul_mul_tmul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hz : T.twist * (T.r j * T.l i) =
      ∑ l, T.r j * T.r l * (T.l l * T.l i) := by
    rw [← mul_assoc,(T.twist_commute hs (T.r j)).eq]
    simp only [twist,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [hz,TensorProduct.sum_tmul]

theorem curl_comul (hs : Function.Involutive S) :
    comul (R:=k) T.curl * T.monodromy = T.curl ⊗ₜ[k] T.curl := by
  have dm : T.monodromy = (T.curl ⊗ₜ[k] T.curl) * comul (R:=k) T.twist := by
    rw [T.twist_comul hs,← mul_assoc,Algebra.TensorProduct.tmul_mul_tmul,
      T.curl_twist hs,← Algebra.TensorProduct.one_def,one_mul]
  have c : Commute (comul (R:=k) T.curl) (T.curl ⊗ₜ[k] T.curl) := by
    generalize comul (R:=k) T.curl = w
    induction w using TensorProduct.induction_on with
    | zero => exact Commute.zero_left _
    | add x y hx hy => exact hx.add_left hy
    | tmul x y =>
      change (x ⊗ₜ[k] y) * _ = _ * _
      rw [Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
        (T.curl_commute hs x).eq,(T.curl_commute hs y).eq]
  rw [dm,← mul_assoc,c.eq,mul_assoc,← Bialgebra.comul_mul,T.curl_twist hs,
    Bialgebra.comul_one,mul_one]

end Crossing
end LeanK6.ColoredSpheres.Braid
