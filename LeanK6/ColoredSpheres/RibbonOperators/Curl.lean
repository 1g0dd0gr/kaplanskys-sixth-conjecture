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

public import LeanK6.ColoredSpheres.RibbonOperators.Reverse

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The curl is central and has a two-sided inverse -/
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

theorem counit_curl : counit (R:=k) T.curl = 1 := by
  have h := congrArg (counit (R:=k) (A:=J)) T.counit_l
  simpa only [curl,map_sum,map_smul,Bialgebra.counit_mul,counit_antipode,Bialgebra.counit_one,
    smul_eq_mul,mul_comm] using h

private theorem opposite_cancel {x : J} (r : Repr k x (J × J)) (hs : Function.Involutive S) :
    ∑ i ∈ r.index, r.right i * S (r.left i) = counit (R:=k) x • (1 : J) := by
  have h := congrArg S (sum_mul_antipode_eq_smul r)
  simpa only [map_sum,antipode_product k,hs _,map_smul,antipode_one] using h

private theorem move (hs : Function.Involutive S) (x : J) :
    ∑ i ∈ (ℛ k x).index, (ℛ k x).left i * T.curl * S ((ℛ k x).right i) =
      counit (R:=k) x • T.curl := by
  let F := (LinearMap.mul' k J).comp ((S).lTensor J)
  let r := ℛ k x
  have h := congrArg (fun z => F (TensorProduct.comm k J J z)) (T.inter_raw x)
  rw [← r.eq,raw] at h
  simp only [map_sum,TensorProduct.comm_tmul] at h
  conv_lhs at h => rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  conv_rhs at h => rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  simp only [F,map_sum,Algebra.TensorProduct.tmul_mul_tmul,LinearMap.comp_apply,
    TensorProduct.comm_tmul,LinearMap.lTensor_tmul,LinearMap.mul'_apply,antipode_product k] at h
  simp only [curl,Finset.mul_sum,Finset.sum_mul,← mul_assoc]
  have hr : (∑ i ∈ r.index, ∑ j, r.left i * T.r j * S (T.l j) * S (r.right i)) =
      ∑ j, ∑ i ∈ r.index, T.r j * r.right i * S (r.left i) * S (T.l j) := by
    simpa only [mul_assoc] using h.symm
  rw [hr]
  simp only [← Finset.sum_mul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h0 (i : J × J) : T.r j * r.right i * S (r.left i) = T.r j * (r.right i * S (r.left i)) := mul_assoc ..
  simp only [h0,← Finset.mul_sum,opposite_cancel r hs,mul_smul_comm,mul_one,smul_mul_assoc]

theorem curl_commute (hs : Function.Involutive S) (x : J) : Commute T.curl x := by
  let F := LinearMap.mulLeft k T.curl
  let G := LinearMap.mulRight k T.curl
  have h : conv F S = conv G S := by
    ext y
    rw [conv_apply,conv_apply]
    simp only [F,G,LinearMap.mulLeft_apply,LinearMap.mulRight_apply]
    rw [T.move hs]
    simp only [mul_assoc,← Finset.mul_sum,sum_mul_antipode_eq_smul,mul_smul_comm,mul_one]
  have hs' : conv S LinearMap.id = convUnit := conv_antipode_left (AlgHom.id k J)
  have hf : F = G := by
    rw [← convUnit_right F,← convUnit_right G,← hs',← conv_assoc,← conv_assoc,h]
  exact DFunLike.congr_fun hf x

theorem antipode_reverse_curl (hs : Function.Involutive S) :
    S (T.reverse hs).curl = ∑ i, T.r i * T.l i := by
  have h := congrArg (fun z => LinearMap.mul' k J (TensorProduct.comm k J J z)) T.simultaneous
  simpa only [T.curl_reverse hs,raw,map_sum,LinearMap.mul'_apply,TensorProduct.comm_tmul,
    antipode_product k] using h

theorem curl_mul_reverse (hs : Function.Involutive S) :
    T.curl * S (T.reverse hs).curl = 1 := by
  let F := (LinearMap.mul' k J).comp (((S).rTensor J).comp (TensorProduct.comm k J J).toLinearMap)
  have hf (x : J) : F (comul x) = counit (R:=k) x • (1:J) := by
    rw [← (ℛ k x).eq]
    simpa only [F,map_sum,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearMap.rTensor_tmul,
      TensorProduct.comm_tmul,LinearMap.mul'_apply] using reverse_cancel (ℛ k x) hs
  have h := congrArg (fun z => LinearMap.mul' k J (TensorProduct.comm k J J (F.rTensor J z))) T.hex_l
  simp only [map_sum,LinearMap.rTensor_tmul,hf,TensorProduct.comm_tmul,LinearMap.mul'_apply,
    mul_smul_comm,mul_one,T.counit_l] at h
  rw [T.antipode_reverse_curl hs,Finset.mul_sum,h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,(T.curl_commute hs (T.r i)).eq]
  simp only [curl,Finset.mul_sum,Finset.sum_mul,F,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    LinearMap.rTensor_tmul,TensorProduct.comm_tmul,LinearMap.mul'_apply,mul_assoc]

theorem reverse_mul_curl (hs : Function.Involutive S) :
    S (T.reverse hs).curl * T.curl = 1 := by
  rw [← (T.curl_commute hs _).eq,T.curl_mul_reverse hs]

end Crossing

end LeanK6.ColoredSpheres.Braid

