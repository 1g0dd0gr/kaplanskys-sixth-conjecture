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
public import LeanK6.Algebra.Antipode.AntipodeCoproduct
public import Mathlib.RingTheory.TensorProduct.Finite

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The regular module absorbs every finite module under the diagonal action -/
noncomputable section
open LeanK6.RegularTrace
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace TwistOrders
open LeanK6.PeriodMaps.InvariantIntegral
variable {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] (a : J →ₐ[k] Module.End k X)
  (b : J →ₐ[k] Module.End k Y) (c : J →ₐ[k] Module.End k Z)

def reg (k J : Type*) [Field k] [Ring J] [Algebra k J] : J →ₐ[k] Module.End k J := Algebra.lmul k J

theorem reg_apply (g h : J) : reg k J g h = g * h := rfl

def sweep (f : J →ₗ[k] Module.End k X) : Module.End k (J ⊗[k] X) :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun h x => ((LinearMap.applyₗ x).comp f).lTensor J (comul h))
    (by intro g h x; rw [map_add,map_add])
    (by intro r h x; rw [map_smul,map_smul])
    (by
      intro h x y
      rw [← (ℛ k h).eq]
      simp only [map_sum,LinearMap.lTensor_tmul,LinearMap.comp_apply]
      change (∑ i ∈ (ℛ k h).index, (ℛ k h).left i ⊗ₜ[k] f ((ℛ k h).right i) (x+y)) = _
      simp only [map_add,TensorProduct.tmul_add,Finset.sum_add_distrib]
      rfl)
    (by
      intro r h x
      rw [← (ℛ k h).eq]
      simp only [map_sum,LinearMap.lTensor_tmul,LinearMap.comp_apply]
      change (∑ i ∈ (ℛ k h).index, (ℛ k h).left i ⊗ₜ[k] f ((ℛ k h).right i) (r • x)) = _
      simp only [map_smul,TensorProduct.tmul_smul,Finset.smul_sum]
      rfl))

theorem sweep_apply (f : J →ₗ[k] Module.End k X) {g : J} (r : Repr k g (J × J)) (x : X) :
    sweep f (g ⊗ₜ[k] x) = ∑ i ∈ r.index, r.left i ⊗ₜ[k] f (r.right i) x := by
  change ((LinearMap.applyₗ x).comp f).lTensor J (comul g) = _
  rw [← r.eq]
  simp only [map_sum,LinearMap.lTensor_tmul]
  rfl

theorem sweep_surj : Function.Surjective (sweep a.toLinearMap) := by
  let f := a.toLinearMap.comp (antipode k)
  refine Function.RightInverse.surjective (g:=sweep f) ?_
  intro z
  induction z using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul g x =>
    let r := ℛ k g
    have h := congrArg ((acts a x).lTensor J) (tensor_cancel r)
    simp only [map_sum,LinearMap.lTensor_tmul,acts_apply,map_mul,mul_apply_eq_comp,map_one,
      one_apply_eq_self] at h
    rw [sweep_apply _ r,map_sum]
    simp_rw [fun i => sweep_apply a.toLinearMap (ℛ k (r.left i)) (f (r.right i) x)]
    exact h

def shear [Module.Finite k J] [Module.Finite k X] : J ⊗[k] X ≃ₗ[k] J ⊗[k] X :=
  LinearEquiv.ofBijective (sweep a.toLinearMap)
    ⟨LinearMap.injective_iff_surjective.mpr (sweep_surj a),sweep_surj a⟩

theorem shear_equiv [Module.Finite k J] [Module.Finite k X] (g : J) (z : J ⊗[k] X) :
    shear a ((reg k J g).rTensor X z) = pair (reg k J) a g (shear a z) := by
  induction z using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul h x =>
    let r := ℛ k g
    let t := ℛ k h
    rw [LinearMap.rTensor_tmul,reg_apply]
    change (acts a x).lTensor J (comul (g*h)) =
      pair (reg k J) a g (sweep a.toLinearMap (h ⊗ₜ[k] x))
    rw [Bialgebra.comul_mul,← r.eq,← t.eq,Finset.mul_sum,sweep_apply _ t,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul,map_sum,pair_apply _ _ r]
    simp only [Algebra.TensorProduct.tmul_mul_tmul,LinearMap.lTensor_tmul,acts_apply,
      reg_apply,map_mul,mul_apply_eq_comp,AlgHom.toLinearMap_apply]

end TwistOrders

end LeanK6.ColoredSpheres.Braid

