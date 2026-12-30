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

public import LeanK6.ColoredSpheres.RibbonOperators.Hexagon
public import LeanK6.ColoredSpheres.BarComplex.Etale

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # The two embeddings associated to a braided commutative algebra -/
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

def UnitAction : Prop := ∀ g, ρ g 1 = counit (R:=k) g • (1:A)

def Braided : Prop := ∀ x y, x * y = ∑ i, ρ (T.r i) y * ρ (T.l i) x

theorem braided_mul (h : Braided ρ T) (z : A ⊗[k] A) :
    LinearMap.mul' k A (T.block ρ ρ z) = LinearMap.mul' k A z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul x y => rw [T.block_tmul,map_sum]; exact (h x y).symm

theorem opposite (h : Braided ρ T) (hs : Function.Involutive S) :
    Braided ρ (T.reverse hs) := by
  intro x y
  have H := braided_mul ρ T h ((T.block ρ ρ).symm (x ⊗ₜ[k] y))
  rw [LinearEquiv.apply_symm_apply,← T.reverse_block ρ ρ hs,
    (T.reverse hs).block_tmul,map_sum] at H
  exact H

def wire : A →ₗ[k] J ⊗[k] A where
  toFun x := ∑ i, T.r i ⊗ₜ[k] ρ (T.l i) x
  map_add' := by intros; simp only [map_add,TensorProduct.tmul_add,Finset.sum_add_distrib]
  map_smul' := by
    intros
    simp only [map_smul,RingHom.id_apply,TensorProduct.tmul_smul,Finset.smul_sum]

theorem wire_apply (x : A) : wire ρ T x = ∑ i, T.r i ⊗ₜ[k] ρ (T.l i) x := rfl

theorem wire_unit (h : UnitAction ρ) : wire ρ T 1 = 1 := by
  rw [wire_apply]
  have hw := congrArg ((TensorProduct.mk k J A).flip (1:A)) T.counit_l
  simp only [map_sum,map_smul,LinearMap.flip_apply,TensorProduct.mk_apply] at hw
  simp only [h _,TensorProduct.tmul_smul,Algebra.TensorProduct.one_def]
  exact hw

theorem wire_product (hm : MultActionCompat ρ) (x y : A) :
    wire ρ T (x*y) = wire ρ T x * wire ρ T y := by
  let f := (LinearMap.mul' k A).comp (TensorProduct.map (acts ρ x) (acts ρ y))
  have hf (g : J) : f (comul (R:=k) g) = ρ g (x*y) := by
    rw [← (ℛ k g).eq,map_sum,hm]
    rfl
  have he := congrArg (fun z => TensorProduct.comm k A J (f.rTensor J z)) T.hex_l
  simp only [map_sum,LinearMap.rTensor_tmul,hf,TensorProduct.comm_tmul] at he
  rw [wire_apply,wire_apply,wire_apply,Finset.sum_mul]
  simp only [Finset.mul_sum,Algebra.TensorProduct.tmul_mul_tmul]
  exact he

end Channel
end LeanK6.ColoredSpheres.Braid


