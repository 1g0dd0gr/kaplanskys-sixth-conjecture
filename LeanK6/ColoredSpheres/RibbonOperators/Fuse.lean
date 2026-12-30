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

public import LeanK6.ColoredSpheres.RibbonOperators.Frame
public import LeanK6.ColoredSpheres.RibbonOperators.Product

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Equivariance of the diagonal fusion map -/
noncomputable section
open LeanK6.RegularTrace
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

theorem two_actions (g h : J) (F : Module.End k X) (G : Module.End k Y) :
    pair (endAction a) (endAction b) (g ⊗ₜ[k] h) (F ⊗ₜ[k] G) =
      ∑ i ∈ (ℛ k g).index, ∑ j ∈ (ℛ k h).index,
        (a ((ℛ k g).left i) * F * a (S ((ℛ k h).left j))) ⊗ₜ[k]
        (b ((ℛ k g).right i) * G * b (S ((ℛ k h).right j))) := by
  rw [pair_eq,Crossing.prod_comul,← (ℛ k g).eq,← (ℛ k h).eq]
  simp only [TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum,map_sum,
    Algebra.TensorProduct.tensorTensorTensorComm_tmul,LinearMap.sum_apply,pairAction_tmul,
    endAction_apply]

theorem opp_pair (g h : J) (F : Module.End k X) (G : Module.End k Y) (z : X ⊗[k] Y) :
    homTensorHomMap (.id k) X Y X Y (pair (endAction a) (endAction b) (g ⊗ₜ[k] h)
      (F ⊗ₜ[k] G)) z =
      pair a b g (TensorProduct.map F G
        (pairAction a b (TensorProduct.comm k J J (comul (S h))) z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [two_actions,antipode_comul]
    simp only [map_sum,LinearMap.sum_apply,homTensorHomMap_apply,
      mul_apply_eq_comp,TensorProduct.map_tmul,TensorProduct.comm_tmul,pairAction_tmul,
      pair_apply a b (ℛ k g)]
    exact Finset.sum_comm

variable [Module.Finite k X] [Module.Finite k Y]

theorem fuse_raw (z : Module.End k X ⊗[k] Module.End k Y) (x : X ⊗[k] Y) :
    fuse a b T z x = homTensorHomMap (.id k) X Y X Y z (pairAction a b T.raw x) := by
  rw [fuse,LinearEquiv.trans_apply,homTensorHomEquiv_apply]; rfl

theorem fuse_equiv : Equivariant (pair (endAction a) (endAction b))
    (endAction (pair a b)) (fuse a b T).toLinearMap := by
  intro g z
  induction g using TensorProduct.induction_on with
  | zero => simp
  | add g h hg hh => simp only [map_add,LinearMap.add_apply,hg,hh]
  | tmul g h =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add,hz,hw]
    | tmul F G =>
      apply LinearMap.ext
      intro x
      simp only [LinearEquiv.coe_toLinearMap,fuse_raw,opp_pair,endAction_eval,homTensorHomMap_apply]
      rw [← mul_apply_eq_comp (pairAction a b _) (pairAction a b T.raw),← map_mul,← T.inter_raw,map_mul,mul_apply_eq_comp]
      rfl

end RibbonOperators

end LeanK6.ColoredSpheres.Braid
