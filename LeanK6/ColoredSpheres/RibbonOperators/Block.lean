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

public import LeanK6.ColoredSpheres.RibbonOperators.Pair
public import LeanK6.ColoredSpheres.RibbonOperators.Reverse

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Naturality and monodromy of invertible block braids on tensor products
-/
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

theorem switch_action (z : X ⊗[k] Y) (R : J ⊗[k] J) :
    TensorProduct.comm k X Y (pairAction a b R z) =
      pairAction b a (TensorProduct.comm k J J R) (TensorProduct.comm k X Y z) := by
  induction R using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | tmul u v =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => simp only [pairAction_tmul,TensorProduct.comm_tmul]

def linearRaw : X ⊗[k] Y ≃ₗ[k] X ⊗[k] Y where
  toLinearMap := pairAction a b T.raw
  invFun := pairAction a b T.invRaw
  left_inv z := by
    change (pairAction a b T.invRaw * pairAction a b T.raw) z = z
    rw [← map_mul,T.inv_mul,map_one]
    rfl
  right_inv z := by
    change (pairAction a b T.raw * pairAction a b T.invRaw) z = z
    rw [← map_mul,T.mul_inv,map_one]
    rfl

def block : X ⊗[k] Y ≃ₗ[k] Y ⊗[k] X :=
  (T.linearRaw a b).trans (TensorProduct.comm k X Y)

theorem block_apply (z : X ⊗[k] Y) :
    T.block a b z = TensorProduct.comm k X Y (pairAction a b T.raw z) := rfl

theorem block_tmul (x : X) (y : Y) : T.block a b (x ⊗ₜ[k] y) =
    ∑ i, b (T.r i) y ⊗ₜ[k] a (T.l i) x := by
  simp only [block_apply,raw,map_sum,LinearMap.sum_apply,pairAction_tmul,TensorProduct.comm_tmul]

theorem block_symm_tmul (x : X) (y : Y) : (T.block a b).symm (y ⊗ₜ[k] x) =
    ∑ i, a (S (T.l i)) x ⊗ₜ[k] b (T.r i) y := by
  change pairAction a b T.invRaw (x ⊗ₜ[k] y) = _
  simp only [invRaw,map_sum,LinearMap.sum_apply,pairAction_tmul]

theorem reverse_block (hs : Function.Involutive S) :
    (T.reverse hs).block b a = (T.block a b).symm := by
  ext y
  rw [(T.reverse hs).block_apply,switch_action,(T.reverse hs).flip_raw,T.reverse_flip hs]
  rfl

theorem block_equivariant : Equivariant (pair a b) (pair b a) (T.block a b).toLinearMap := by
  intro g z
  change T.block a b (pair a b g z) = pair b a g (T.block a b z)
  rw [block_apply,block_apply,pair_eq,pair_eq,← mul_apply_eq_comp,← map_mul,T.inter_raw,
    map_mul,mul_apply_eq_comp,switch_action]
  exact congrArg (fun t => pairAction b a t _) ((TensorProduct.comm k J J).symm_apply_apply _)

theorem natural {W : Type*} [AddCommGroup W] [Module k W] (d : J →ₐ[k] Module.End k W)
    (f : X →ₗ[k] Y) (g : Z →ₗ[k] W)
    (hf : Equivariant a b f) (hg : Equivariant c d g) (z : X ⊗[k] Z) :
    T.block b d (TensorProduct.map f g z) = TensorProduct.map g f (T.block a c z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => simp only [TensorProduct.map_tmul,block_tmul,map_sum,hf _ _,hg _ _]

def fullTurn : X ⊗[k] Y ≃ₗ[k] X ⊗[k] Y := (T.block a b).trans (T.block b a)

theorem fullTurn_apply (z : X ⊗[k] Y) : T.fullTurn a b z = T.block b a (T.block a b z) := rfl

theorem fullTurn_eq (z : X ⊗[k] Y) :
    T.fullTurn a b z = pairAction a b T.monodromy z := by
  rw [fullTurn_apply,block_apply,block_apply,switch_action b a,T.flip_raw]
  change pairAction a b T.flip ((TensorProduct.comm k X Y).symm (TensorProduct.comm k X Y _)) = _
  rw [LinearEquiv.symm_apply_apply,monodromy,map_mul,mul_apply_eq_comp]

theorem fullTurn_equivariant : Equivariant (pair a b) (pair a b) (T.fullTurn a b).toLinearMap := by
  intro g z
  exact (congrArg (T.block b a) (T.block_equivariant a b g z)).trans
    (T.block_equivariant b a g (T.block a b z))

end Crossing

end LeanK6.ColoredSpheres.Braid

