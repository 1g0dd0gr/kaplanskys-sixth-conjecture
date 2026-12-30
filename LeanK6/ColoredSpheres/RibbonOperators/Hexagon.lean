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

public import LeanK6.ColoredSpheres.RibbonOperators.Block

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The two block hexagons on elementary tensors and arbitrary inputs -/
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
open LeanK6.TraceBounds.Diagonal LeanK6.PeriodMaps.InvariantIntegral
variable {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] (a : J →ₐ[k] Module.End k X)
  (b : J →ₐ[k] Module.End k Y) (c : J →ₐ[k] Module.End k Z)

theorem block_pair_left (x : X) (y : Y) (z : Z) :
    T.block (pair a b) c ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
    ∑ i, ∑ j, c (T.r i) (c (T.r j) z) ⊗ₜ[k] (a (T.l i) x ⊗ₜ[k] b (T.l j) y) := by
  let f := (LinearMap.applyₗ (R:=k) (x ⊗ₜ[k] y)).comp (pairAction a b).toLinearMap
  have h := congrArg (fun t => TensorProduct.comm k _ _ (TensorProduct.map f (acts c z) t)) T.hex_l
  rw [block_tmul]
  simpa only [f,map_sum,TensorProduct.map_tmul,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    acts_apply,LinearMap.applyₗ_apply_apply,TensorProduct.comm_tmul,pairAction_tmul,pair_eq,
    map_mul,mul_apply_eq_comp] using h

theorem block_pair_right (x : X) (y : Y) (z : Z) :
    T.block a (pair b c) (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
    ∑ i, ∑ j, (b (T.r j) y ⊗ₜ[k] c (T.r i) z) ⊗ₜ[k] a (T.l i) (a (T.l j) x) := by
  let f := (LinearMap.applyₗ (R:=k) (y ⊗ₜ[k] z)).comp (pairAction b c).toLinearMap
  have h := congrArg (fun t => TensorProduct.comm k _ _ (TensorProduct.map (acts a x) f t)) T.hex_r
  rw [block_tmul]
  simpa only [f,map_sum,TensorProduct.map_tmul,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    acts_apply,LinearMap.applyₗ_apply_apply,TensorProduct.comm_tmul,pairAction_tmul,pair_eq,
    map_mul,mul_apply_eq_comp] using h

theorem block_left (u : (X ⊗[k] Y) ⊗[k] Z) :
    T.block (pair a b) c u =
      TensorProduct.assoc k Z X Y
        ((T.block a c).toLinearMap.rTensor Y
          ((TensorProduct.assoc k X Z Y).symm
            ((T.block b c).toLinearMap.lTensor X (TensorProduct.assoc k X Y Z u)))) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul w z =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [TensorProduct.add_tmul,map_add,hu,hv]
    | tmul x y =>
      rw [block_pair_left,Finset.sum_comm]
      simp only [TensorProduct.assoc_tmul,TensorProduct.assoc_symm_tmul,LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul,LinearEquiv.coe_toLinearMap,block_tmul,TensorProduct.sum_tmul,
        TensorProduct.tmul_sum,map_sum]

theorem block_right (u : X ⊗[k] (Y ⊗[k] Z)) :
    T.block a (pair b c) u =
      (TensorProduct.assoc k Y Z X).symm
        ((T.block a c).toLinearMap.lTensor Y
          (TensorProduct.assoc k Y X Z
            ((T.block a b).toLinearMap.rTensor Z ((TensorProduct.assoc k X Y Z).symm u)))) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul x w =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [TensorProduct.tmul_add,map_add,hu,hv]
    | tmul y z =>
      rw [block_pair_right,Finset.sum_comm]
      simp only [TensorProduct.assoc_tmul,TensorProduct.assoc_symm_tmul,LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul,LinearEquiv.coe_toLinearMap,block_tmul,TensorProduct.sum_tmul,
        TensorProduct.tmul_sum,map_sum]

end Crossing

end LeanK6.ColoredSpheres.Braid

