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

public import LeanK6.ColoredSpheres.RelativeHomology.NormalizedAveraging

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Sliding an endomorphism across an invariant tensor. No involutivity
is needed for this orientation. -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
local notation "S" => antipode k (A := J)
local notation "ε" => counit (R := k) (A := J)
open LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.TraceBounds.Diagonal
variable (E : Integral k J)
variable {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z]
    (a : J →ₐ[k] Module.End k X) (b : J →ₐ[k] Module.End k Y)
    (c : J →ₐ[k] Module.End k Z)

theorem mixed_cancel {g : J} (r : Repr k g (J × J)) :
    ∑ i ∈ r.index, (S (r.left i) ⊗ₜ[k] (1:J)) * comul (r.right i) =
      (1:J) ⊗ₜ[k] g := by
  let f := (LinearMap.mul k J).comp S
  have h : f 1 1 = (1:J) := by simp [f]
  have hc := cancel_three r f (by intro z; rw [h]; exact sum_antipode_mul_eq_smul _)
  rw [h] at hc
  rw [← hc]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← (ℛ k (r.right i)).eq,Finset.mul_sum]
  simp only [Algebra.TensorProduct.tmul_mul_tmul,one_mul,f,
    LinearMap.comp_apply,LinearMap.mul_apply']

theorem right_end (g : J) (z : X ⊗[k] Y) :
    pairAction a b ((1:J) ⊗ₜ[k] g) z = (b g).lTensor X z := by
  induction z using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul x y => rw [pairAction_tmul,map_one,one_apply_eq_self,LinearMap.lTensor_tmul]

theorem left_end (g : J) (z : X ⊗[k] Y) :
    pairAction a b (g ⊗ₜ[k] (1:J)) z = (a g).rTensor Y z := by
  induction z using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul x y => rw [pairAction_tmul,map_one,one_apply_eq_self,LinearMap.rTensor_tmul]

theorem slide (g : J) (z : X ⊗[k] Y) (hz : z ∈ invSpace (pair a b)) :
    (a (S g)).rTensor Y z = (b g).lTensor X z := by
  let r := ℛ k g
  have hd (t : J) : pairAction a b (comul t) z = ε t • z := hz t
  have he : ∑ i ∈ r.index, ε (r.right i) • r.left i = g := by
    simpa only [map_sum,TensorProduct.rid_tmul,one_smul] using
      congrArg (TensorProduct.rid k J) (sum_tmul_counit_eq r)
  rw [← right_end a b,← mixed_cancel r,map_sum,LinearMap.sum_apply]
  simp only [map_mul,mul_apply_eq_comp,hd,map_smul]
  rw [← left_end a b]
  conv_lhs =>
    rw [← he,map_sum,TensorProduct.sum_tmul,map_sum,LinearMap.sum_apply]
  simp only [map_smul,← TensorProduct.smul_tmul',LinearMap.smul_apply]

theorem slide_symm (hs : Function.Involutive (antipode k (A := J))) (g : J)
    (z : X ⊗[k] Y) (hz : z ∈ invSpace (pair a b)) :
    (a g).rTensor Y z = (b (S g)).lTensor X z := by
  have h := slide a b (S g) z hz
  rw [hs g] at h
  exact h

end LeanK6.PeriodMaps.InvariantIntegral
