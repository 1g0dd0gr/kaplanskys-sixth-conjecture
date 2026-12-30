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

public import LeanK6.ColoredSpheres.RibbonOperators.Tails

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Opposite cancellation for stability of dependencies -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
namespace Tails
open LeanK6.PeriodMaps.InvariantIntegral
variable {A : Type*} [Ring A] [Algebra k A]

variable {ρ : J →ₐ[k] Module.End k A} {δ : A →ₐ[k] A} {W U V : Submodule k A}

theorem inv_cancel {x : J} (r : Repr k x (J × J)) (hs : Function.Involutive (antipode k (A := J))) :
    ∑ i ∈ r.index, r.right i * antipode k (r.left i) = counit (R := k) x • (1:J) := by
  have h := congrArg (antipode k) (sum_mul_antipode_eq_smul r)
  simpa only [map_sum,antipode_product k,hs _,map_smul,antipode_one] using h

theorem right_cancel {h : J} (r : Repr k h (J × J)) (hs : Function.Involutive (antipode k (A := J))) :
    ∑ i ∈ r.index, ∑ j ∈ (ℛ k (r.right i)).index,
      ((ℛ k (r.right i)).left j * antipode k (r.left i)) ⊗ₜ[k]
        (ℛ k (r.right i)).right j = 1 ⊗ₜ[k] h := by
  let M : J ⊗[k] J →ₗ[k] J :=
    (LinearMap.mul' k J).comp ((TensorProduct.comm k J J).toLinearMap.comp ((antipode k).rTensor J))
  have he := congrArg ((M.rTensor J).comp (TensorProduct.assoc k J J J).symm.toLinearMap)
    (sum_tmul_tmul_eq r (fun i => ℛ k (r.left i)) (fun i => ℛ k (r.right i)))
  simp only [M,map_sum,LinearMap.rTensor_tmul,LinearMap.comp_apply,LinearMap.mul'_apply,
    LinearEquiv.coe_coe,TensorProduct.assoc_symm_tmul,TensorProduct.comm_tmul] at he
  rw [← he]
  simp only [← TensorProduct.sum_tmul, inv_cancel _ hs,TensorProduct.smul_tmul,
    ← TensorProduct.tmul_sum,sum_counit_smul]

theorem mul_act (hm : MultActionCompat ρ) (hs : Function.Involutive (antipode k (A:=J)))
    {g : J} (r : Repr k g (J × J)) (x y : A) :
    x * ρ g y = ∑ i ∈ r.index, ρ (r.right i) (ρ (antipode k (r.left i)) x * y) := by
  let Φ := (LinearMap.mul' k A).comp
    (TensorProduct.map (ρ.toLinearMap.flip x) (ρ.toLinearMap.flip y))
  have he := congrArg Φ (right_cancel r hs)
  simp only [Φ,map_sum,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.mul'_apply,
    LinearMap.flip_apply,AlgHom.toLinearMap_apply,map_mul,mul_apply_eq_comp,map_one,
    one_apply_eq_self] at he
  refine he.symm.trans (Finset.sum_congr rfl ?_)
  intro i _
  exact (hm (r.right i) (ρ (antipode k (r.left i)) x) y).symm

end Tails
end LeanK6.ColoredSpheres.Braid

