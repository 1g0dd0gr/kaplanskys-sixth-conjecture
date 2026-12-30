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
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Product crossing, diagonal double and product identities -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace Crossing
variable (T R : Crossing k J)
local notation "D" => J ⊗[k] J
local notation "τ" => Algebra.TensorProduct.tensorTensorTensorComm k k k k J J J J
local notation "A₁" => fun i : Fin T.n × Fin R.n => T.l (Prod.fst i) ⊗ₜ[k] R.l (Prod.snd i)
local notation "A₂" => fun i : Fin T.n × Fin R.n => T.r (Prod.fst i) ⊗ₜ[k] R.r (Prod.snd i)

theorem prod_raw :
    (∑ i, A₁ i ⊗ₜ[k] A₂ i) = τ (T.raw ⊗ₜ[k] R.raw) := by
  simp only [Fintype.sum_prod_type,raw,TensorProduct.tmul_sum,TensorProduct.sum_tmul,
    map_sum,Algebra.TensorProduct.tensorTensorTensorComm_tmul]
  exact Finset.sum_comm

theorem prod_comul (x y : J) :
    comul (R:=k) (x ⊗ₜ[k] y) = τ (comul x ⊗ₜ[k] comul y) := rfl

theorem prod_flip (x y : D) :
    TensorProduct.comm k (D) (D) (τ (x ⊗ₜ[k] y)) =
      τ (TensorProduct.comm k J J x ⊗ₜ[k] TensorProduct.comm k J J y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [TensorProduct.add_tmul,map_add,hx,hz]
  | tmul u v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [TensorProduct.tmul_add,map_add,hy,hz]
    | tmul r s => rfl

theorem prod_inter (g : D) :
    (∑ i, A₁ i ⊗ₜ[k] A₂ i) * comul g =
      TensorProduct.comm k (D) (D) (comul g) * (∑ i, A₁ i ⊗ₜ[k] A₂ i) := by
  rw [prod_raw]
  induction g using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,mul_add,add_mul,hx,hy]
  | tmul x y =>
    rw [prod_comul,prod_flip,← map_mul,← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
      T.inter_raw,R.inter_raw]

theorem prod_hex_l :
    (∑ i, comul (R:=k) (A₁ i) ⊗ₜ[k] A₂ i) =
      ∑ i, ∑ j, (A₁ i ⊗ₜ[k] A₁ j) ⊗ₜ[k] (A₂ i * A₂ j) := by
  let F := ((τ).toLinearMap.rTensor (D)).comp
    (TensorProduct.tensorTensorTensorComm k (D) J (D) J).toLinearMap
  have h := congrArg F (congrArg₂ (fun x y => x ⊗ₜ[k] y) T.hex_l R.hex_l)
  simp only [TensorProduct.sum_tmul] at h
  simp only [F,TensorProduct.tmul_sum,map_sum,LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap,TensorProduct.tensorTensorTensorComm_tmul,LinearMap.rTensor_tmul,
    AlgEquiv.toLinearMap_apply,Algebra.TensorProduct.tensorTensorTensorComm_tmul] at h
  simp only [Fintype.sum_prod_type,prod_comul,Algebra.TensorProduct.tmul_mul_tmul]
  rw [h]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem prod_hex_r :
    (∑ i, A₁ i ⊗ₜ[k] comul (R:=k) (A₂ i)) =
      ∑ i, ∑ j, (A₁ i * A₁ j) ⊗ₜ[k] (A₂ j ⊗ₜ[k] A₂ i) := by
  let F := ((τ).toLinearMap.lTensor (D)).comp
    (TensorProduct.tensorTensorTensorComm k J (D) J (D)).toLinearMap
  have h := congrArg F (congrArg₂ (fun x y => x ⊗ₜ[k] y) T.hex_r R.hex_r)
  simp only [TensorProduct.sum_tmul] at h
  simp only [F,TensorProduct.tmul_sum,map_sum,LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap,TensorProduct.tensorTensorTensorComm_tmul,LinearMap.lTensor_tmul,
    AlgEquiv.toLinearMap_apply,Algebra.TensorProduct.tensorTensorTensorComm_tmul] at h
  simp only [Fintype.sum_prod_type,prod_comul,Algebra.TensorProduct.tmul_mul_tmul]
  rw [h]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem prod_counit_l : ∑ i, counit (R:=k) (A₁ i) • A₂ i = 1 := by
  have h := congrArg₂ (fun x y => x ⊗ₜ[k] y) T.counit_l R.counit_l
  simp only [TensorProduct.tmul_sum,TensorProduct.sum_tmul,TensorProduct.smul_tmul_smul] at h
  simp only [Fintype.sum_prod_type,TensorProduct.counit_tmul,smul_eq_mul]
  rw [Finset.sum_comm]
  rw [Algebra.TensorProduct.one_def]
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

theorem prod_counit_r : ∑ i, counit (R:=k) (A₂ i) • A₁ i = 1 := by
  have h := congrArg₂ (fun x y => x ⊗ₜ[k] y) T.counit_r R.counit_r
  simp only [TensorProduct.tmul_sum,TensorProduct.sum_tmul,TensorProduct.smul_tmul_smul] at h
  simp only [Fintype.sum_prod_type,TensorProduct.counit_tmul,smul_eq_mul]
  rw [Finset.sum_comm]
  rw [Algebra.TensorProduct.one_def]
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

def product : Crossing k (D) := reindex A₁ A₂ (prod_inter T R) (prod_hex_l T R)
  (prod_hex_r T R) (prod_counit_l T R) (prod_counit_r T R)

theorem product_sum {V : Type*} [AddCommMonoid V] (F : (D) → (D) → V) :
    (∑ i, F ((T.product R).l i) ((T.product R).r i)) =
      ∑ i, ∑ j, F (T.l i ⊗ₜ[k] R.l j) (T.r i ⊗ₜ[k] R.r j) := by
  rw [← Fintype.sum_prod_type' (fun i j => F (T.l i ⊗ₜ[k] R.l j) (T.r i ⊗ₜ[k] R.r j))]
  exact (Fintype.equivFin (Fin T.n × Fin R.n)).symm.sum_comp (fun i => F (A₁ i) (A₂ i))

theorem prod_antipode (x y : J) :
    antipode k (x ⊗ₜ[k] y) = antipode k x ⊗ₜ[k] antipode k y := rfl

theorem prod_involutive (hs : Function.Involutive (antipode k (A:=J))) :
    Function.Involutive (antipode k (A:=D)) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => rw [prod_antipode,prod_antipode,hs,hs]

theorem product_curl :
    (T.product R).curl = T.curl ⊗ₜ[k] R.curl := by
  rw [curl,T.product_sum R (fun x y => y * antipode k x)]
  simp only [prod_antipode,Algebra.TensorProduct.tmul_mul_tmul,curl,TensorProduct.tmul_sum,
    TensorProduct.sum_tmul]
  exact Finset.sum_comm

def doubled (hs : Function.Involutive (antipode k (A:=J))) : Crossing k (D) :=
  T.product (T.reverse hs)

end Crossing

end LeanK6.ColoredSpheres.Braid
