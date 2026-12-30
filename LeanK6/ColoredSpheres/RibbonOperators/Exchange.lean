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

public import LeanK6.ColoredSpheres.RibbonOperators.Wire
public import LeanK6.ColoredSpheres.RibbonOperators.Shear

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Mixed Yang–Baxter exchange and braided commutativity -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace Channel
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal
variable {A : Type*} [Ring A] [Algebra k A] (ρ : J →ₐ[k] Module.End k A)
  (T : Crossing k J)
local notation "S" => antipode k (A:=J)

theorem exchange (U : Crossing k J) (h : Braided ρ U) (x y : A) :
    wire ρ U x * wire ρ T y =
    ∑ i, wire ρ T (ρ (U.r i) y) * wire ρ U (ρ (U.l i) x) := by
  let β := TwistOrders.reg k J
  let C := (LinearMap.mul' k A).lTensor J ∘ₗ (TensorProduct.assoc k J A A).toLinearMap
  have H := congrArg C (U.natural ρ ρ (pair ρ β) (pair β ρ)
    LinearMap.id (T.block ρ β).toLinearMap (fun _ _ => rfl) (T.block_equivariant ρ β)
    (x ⊗ₜ[k] (y ⊗ₜ[k] (1:J))))
  simp only [TensorProduct.map_tmul,LinearMap.id_apply,LinearEquiv.coe_coe,
    T.block_tmul,U.block_pair_right,map_sum,TensorProduct.tmul_sum,TensorProduct.sum_tmul,
    C,LinearMap.comp_apply,TensorProduct.assoc_tmul,LinearMap.lTensor_tmul,
    LinearMap.mul'_apply,β,TwistOrders.reg_apply,mul_one] at H
  rw [wire_apply,wire_apply,Finset.sum_mul]
  simp only [Finset.mul_sum,Algebra.TensorProduct.tmul_mul_tmul]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (H.trans ?_)
  · apply Finset.sum_congr rfl
    intro j _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [h _ _,TensorProduct.tmul_sum]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    rw [wire_apply,wire_apply,Finset.mul_sum]
    simp only [Finset.sum_mul,Algebra.TensorProduct.tmul_mul_tmul]

end Channel
end LeanK6.ColoredSpheres.Braid

