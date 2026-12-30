/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/-
Equivariant right-module sections by the invariant separability element.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Simple

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal LeanK6.TraceBounds.AntipodeTrace
open LeanK6.ColoredSpheres.Braid.Tails
variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]


/-- A unital right module over a J-module algebra, in coordinates. -/
structure RightAction {C U : Type*} [Ring C] [Algebra k C] [AddCommGroup U] [Module k U]
    (σ : J →ₐ[k] Module.End k C) (α : J →ₐ[k] Module.End k U) where
  act : U →ₗ[k] C →ₗ[k] U
  unit : ∀ x, act x 1 = x
  assoc : ∀ x a b, act (act x a) b = act x (a*b)
  compat : ∀ h x a, α h (act x a) =
    ∑ i ∈ (ℛ k h).index, act (α ((ℛ k h).left i) x) (σ ((ℛ k h).right i) a)

namespace RightAction
variable {C U V : Type*} [Ring C] [Algebra k C] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V]
  {σ : J →ₐ[k] Module.End k C} {α : J →ₐ[k] Module.End k U} {β : J →ₐ[k] Module.End k V}

variable (M : RightAction σ α)

/-- Act on the first factor of the separability element. -/
def expand (z : C ⊗[k] C) : U →ₗ[k] U ⊗[k] C :=
  (LinearMap.applyₗ z).comp ((LinearMap.rTensorHom C).comp M.act)

theorem expand_apply (z : C ⊗[k] C) (x : U) :
    M.expand z x = (M.act x).rTensor C z := rfl

theorem expand_tmul (a b : C) (x : U) :
    M.expand (a ⊗ₜ[k] b) x = M.act x a ⊗ₜ[k] b := LinearMap.rTensor_tmul _ _ _ _

theorem expand_mul (s : SplitMul k C) (x : U) :
    TensorProduct.lift M.act (M.expand (s.sec 1) x) = x := by
  have h (z : C ⊗[k] C) :
      TensorProduct.lift M.act (M.expand z x) = M.act x (LinearMap.mul' k C z) := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [expand_apply,map_add] at *; rw [ha,hb]
    | tmul a b => rw [expand_tmul,TensorProduct.lift.tmul,LinearMap.mul'_apply,M.assoc]
  rw [h,s.splits,M.unit]

theorem expand_right (s : SplitMul k C) (x : U) (c : C) :
    M.expand (s.sec 1) (M.act x c) = (LinearMap.mulRight k c).lTensor U (M.expand (s.sec 1) x) := by
  have h₁ (z : C ⊗[k] C) : M.expand z (M.act x c) =
      M.expand (TensorProduct.map (LinearMap.mulLeft k c) LinearMap.id z) x := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [expand_apply,map_add] at *; rw [ha,hb]
    | tmul a b => rw [expand_tmul,TensorProduct.map_tmul,expand_tmul,M.assoc,
        LinearMap.mulLeft_apply,LinearMap.id_apply]
  have h₂ (z : C ⊗[k] C) : (LinearMap.mulRight k c).lTensor U (M.expand z x) =
      M.expand (TensorProduct.map LinearMap.id (LinearMap.mulRight k c) z) x := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [expand_apply,map_add] at *; rw [ha,hb]
    | tmul a b => rw [expand_tmul,TensorProduct.map_tmul,expand_tmul,
        LinearMap.lTensor_tmul,LinearMap.id_apply]
  rw [h₁,h₂,← s.left,← s.right,mul_one,one_mul]

/-- Reassociate the three copies of the Hopf algebra acting on x ⊗ z. -/
theorem reassociate (z : C ⊗[k] C) (x : U) (h : J) :
    (∑ i ∈ (ℛ k h).index, TensorProduct.map (α ((ℛ k h).left i)) (σ ((ℛ k h).right i))
      (M.expand z x)) =
    ∑ i ∈ (ℛ k h).index, M.expand
      (∑ l ∈ (ℛ k ((ℛ k h).right i)).index,
        TensorProduct.map (σ ((ℛ k ((ℛ k h).right i)).left l))
          (σ ((ℛ k ((ℛ k h).right i)).right l)) z) (α ((ℛ k h).left i) x) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb =>
    simp only [expand_apply,map_add,Finset.sum_add_distrib] at *
    rw [ha,hb]
  | tmul a b =>
    let L : J ⊗[k] (J ⊗[k] J) →ₗ[k] U ⊗[k] C :=
      ((TensorProduct.lift M.act).rTensor C).comp
        ((TensorProduct.assoc k U C C).symm.toLinearMap.comp
          (TensorProduct.map (acts α x) (TensorProduct.map (acts σ a) (acts σ b))))
    have hl (u v w : J) : L (u ⊗ₜ[k] (v ⊗ₜ[k] w)) =
        M.act (α u x) (σ v a) ⊗ₜ[k] σ w b := by
      simp only [L,LinearMap.comp_apply,TensorProduct.map_tmul,LinearEquiv.coe_toLinearMap,
        TensorProduct.assoc_symm_tmul,LinearMap.rTensor_tmul,TensorProduct.lift.tmul,acts_apply]
    have he := congrArg L (Coalgebra.coassoc_apply (R:=k) h)
    rw [← (ℛ k h).eq] at he
    simp only [map_sum,LinearMap.rTensor_tmul,LinearMap.lTensor_tmul] at he
    refine Eq.trans ?_ (he.trans ?_)
    · apply Finset.sum_congr rfl
      intro i _
      rw [← (ℛ k ((ℛ k h).left i)).eq,expand_tmul,TensorProduct.map_tmul,M.compat]
      simp only [TensorProduct.sum_tmul,map_sum,TensorProduct.assoc_tmul,hl]
    · apply Finset.sum_congr rfl
      intro i _
      rw [← (ℛ k ((ℛ k h).right i)).eq,expand_apply]
      simp only [TensorProduct.tmul_sum,map_sum,hl,TensorProduct.map_tmul,LinearMap.rTensor_tmul]

theorem expand_equivariant (s : SplitMul k C)
    (hs : ∀ h, (∑ i ∈ (ℛ k h).index, TensorProduct.map
      (σ ((ℛ k h).left i)) (σ ((ℛ k h).right i)) (s.sec 1)) = counit (R:=k) h • s.sec 1)
    (h : J) (x : U) : M.expand (s.sec 1) (α h x) =
      ∑ i ∈ (ℛ k h).index, TensorProduct.map (α ((ℛ k h).left i)) (σ ((ℛ k h).right i))
        (M.expand (s.sec 1) x) := by
  rw [reassociate]
  have h₀ : ∑ i ∈ (ℛ k h).index, counit (R:=k) ((ℛ k h).right i) • (ℛ k h).left i = h := by
    have he := congrArg (TensorProduct.rid k J) (sum_tmul_counit_eq (ℛ k h))
    simpa only [map_sum,TensorProduct.rid_tmul,one_smul] using he
  have he := congrArg ((M.expand (s.sec 1)).comp (acts α x)) h₀
  simp only [LinearMap.comp_apply,acts_apply,map_sum,map_smul,expand_apply] at he
  simp only [hs,expand_apply,map_smul]
  exact he.symm

end RightAction
end Divisibility.InvariantHomology
