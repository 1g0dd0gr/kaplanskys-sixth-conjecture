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

public import LeanK6.ColoredSpheres.RibbonOperators.Fuse

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The product crossing induces the conjugation action on two tensor factors -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
local notation "S" => antipode k (A:=J)
local notation "D" => J ⊗[k] J
variable {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] (a : J →ₐ[k] Module.End k X)
  (b : J →ₐ[k] Module.End k Y) (c : J →ₐ[k] Module.End k Z) (T : Crossing k J)

theorem double_cross_apply (hs : Function.Involutive S) (F : Module.End k X) (G : Module.End k Y) :
    (T.doubled hs).block (endAction a) (endAction b) (F ⊗ₜ[k] G) =
      ∑ i, ∑ j,
        (b (T.r i) * G * b (S (T.l j))) ⊗ₜ[k]
        (a (T.l i) * F * a (T.r j)) := by
  rw [Crossing.doubled,Crossing.block_tmul,T.product_sum (T.reverse hs)
    (fun g h => endAction b h G ⊗ₜ[k] endAction a g F)]
  simp only [Crossing.reverse,endAction_apply,hs _]

variable [Module.Finite k X] [Module.Finite k Y]

theorem clean_pair (F : Module.End k X) (G : Module.End k Y) (i : Fin T.n) (z : Y ⊗[k] X) :
    (∑ j, fuse b a T ((b (T.r i) * G * b (S (T.l j))) ⊗ₜ[k]
        (a (T.l i) * F * a (T.r j))) z) =
      TensorProduct.map (b (T.r i) * G) (a (T.l i) * F) z := by
  let H := TensorProduct.map (b (T.r i) * G) (a (T.l i) * F)
  have h := congrArg (fun t => H (pairAction b a t z)) T.inv_mul
  rw [map_one,one_apply_eq_self,map_mul,mul_apply_eq_comp,Crossing.invRaw,
    map_sum,LinearMap.sum_apply,map_sum] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro j _
  rw [fuse_apply]
  generalize pairAction b a T.raw z = w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [pairAction_tmul,TensorProduct.map_tmul]
    rfl

theorem fuse_braid_apply (hs : Function.Involutive S) (F : Module.End k X) (G : Module.End k Y)
    (x : X) (y : Y) :
    fuse b a T ((T.doubled hs).block (endAction a) (endAction b) (F ⊗ₜ[k] G)) (y ⊗ₜ[k] x) =
      T.block a b (F x ⊗ₜ[k] G y) := by
  rw [double_cross_apply a b T hs]
  simp only [map_sum,LinearMap.sum_apply,clean_pair,TensorProduct.map_tmul,
    mul_apply_eq_comp,T.block_tmul]

theorem fuse_braid (hs : Function.Involutive S) (w : Module.End k X ⊗[k] Module.End k Y)
    (z : X ⊗[k] Y) :
    fuse b a T ((T.doubled hs).block (endAction a) (endAction b) w) (T.block a b z) =
      T.block a b (fuse a b T w z) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add,LinearMap.add_apply,hu,hv]
  | tmul F G =>
    rw [fuse_apply,T.block_apply a b z]
    generalize pairAction a b T.raw z = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add,hu,hv]
    | tmul x y =>
      rw [TensorProduct.comm_tmul,TensorProduct.map_tmul]
      exact fuse_braid_apply a b T hs F G x y

end RibbonOperators

end LeanK6.ColoredSpheres.Braid
