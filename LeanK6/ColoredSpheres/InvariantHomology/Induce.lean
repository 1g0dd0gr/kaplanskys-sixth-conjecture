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
Free local modules and the unit isomorphism.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Evaluation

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

namespace RightAction
variable {A U V : Type*} [Ring A] [Algebra k A] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V]
  {ρ : J →ₐ[k] Module.End k A} {α : J →ₐ[k] Module.End k U} {β : J →ₐ[k] Module.End k V}
  {T : Crossing k J}

variable (M : RightAction ρ α)

section Operations
variable (ρ) (W : Type*) [AddCommGroup W] [Module k W]

/-- On W ⊗ A only the second factor carries the J-action. -/
def freeRep : J →ₐ[k] Module.End k (W ⊗[k] A) where
  toFun h := (ρ h).lTensor W
  map_zero' := by rw [map_zero,LinearMap.lTensor_zero]
  map_add' x y := by rw [map_add,LinearMap.lTensor_add]
  map_one' := by rw [map_one]; exact LinearMap.lTensor_id W A
  map_mul' x y := by rw [map_mul]; exact LinearMap.lTensor_comp W _ _
  commutes' r := by
    rw [ρ.commutes,Algebra.algebraMap_eq_smul_one,LinearMap.lTensor_smul,
      Algebra.algebraMap_eq_smul_one]
    exact congrArg (r • ·) (LinearMap.lTensor_id W A)

theorem freeRep_tmul (g : J) (x : W) (a : A) :
    freeRep ρ W g (x ⊗ₜ[k] a) = x ⊗ₜ[k] ρ g a := LinearMap.lTensor_tmul _ _ _ _

def translate : W ⊗[k] A →ₗ[k] A →ₗ[k] W ⊗[k] A :=
  LinearMap.flip ((LinearMap.lTensorHom W).comp (LinearMap.mul k A).flip)

theorem translate_tmul (x : W) (a b : A) :
    translate W (x ⊗ₜ[k] a) b = x ⊗ₜ[k] (a*b) := by
  exact LinearMap.lTensor_tmul _ _ _ _

end Operations
variable (H : ConnectedEtale ρ T) (W : Type*) [AddCommGroup W] [Module k W]

/-- The free module on a trivial representation W. -/
def free : RightAction ρ (freeRep ρ W) where
  act := translate W
  unit z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,LinearMap.add_apply,hx,hy]
    | tmul x a => rw [translate_tmul,mul_one]
  assoc z a b := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add,LinearMap.add_apply,hx,hy]
    | tmul x c => rw [translate_tmul,translate_tmul,translate_tmul,mul_assoc]
  compat g z b := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add,LinearMap.add_apply,Finset.sum_add_distrib,hx,hy]
    | tmul x c => simp only [freeRep_tmul,translate_tmul,H.mult g c b,TensorProduct.tmul_sum]

theorem free_tmul (x : W) (a b : A) :
    (free H W).act (x ⊗ₜ[k] a) b = x ⊗ₜ[k] (a*b) := translate_tmul W x a b

theorem free_local : (free H W).Local T := by
  refine (free H W).local_iff.mpr ?_
  intro z b
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add,LinearMap.add_apply,Finset.sum_add_distrib,hx,hy]
  | tmul x c =>
    simp only [freeRep_tmul,free_tmul,← TensorProduct.tmul_sum,Channel.sum_turn ρ T H.braided]

/-- The unit maps w to w ⊗ 1 in the invariant space of the free module. -/
def freeUnit : W →ₗ[k] invSpace (freeRep ρ W) :=
  ((TensorProduct.mk k W A).flip 1).codRestrict _ (fun x g => by
    change freeRep ρ W g (x ⊗ₜ[k] (1:A)) = counit (R:=k) g • (x ⊗ₜ[k] (1:A))
    rw [freeRep_tmul,H.unit,TensorProduct.tmul_smul])

theorem freeUnit_apply (x : W) : (freeUnit H W x).val = x ⊗ₜ[k] (1:A) := rfl

variable [CharZero k] [Nontrivial A] [Module.Finite k A]
  [Module.Finite k J] [IsSemisimpleRing J]

theorem freeUnit_bijective : Function.Bijective (freeUnit H W) := by
  constructor
  · intro x y he
    have h := congrArg (fun z : invSpace (freeRep ρ W) =>
      TensorProduct.rid k W ((reg k A).lTensor W z.val)) he
    simp only [freeUnit_apply,LinearMap.lTensor_tmul,TensorProduct.rid_tmul] at h
    exact smul_right_injective W (reg_idempotent_ne_zero k (1:A) one_ne_zero (one_mul _)) h
  · obtain ⟨E⟩ := exists_integral (K:=k) (H:=J)
    have h (z : W ⊗[k] A) : ∃ x : W, x ⊗ₜ[k] (1:A) = freeRep ρ W E.e z := by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy =>
        obtain ⟨x',hx'⟩ := hx
        obtain ⟨y',hy'⟩ := hy
        exact ⟨x'+y',by rw [TensorProduct.add_tmul,hx',hy',map_add]⟩
      | tmul x a =>
        obtain ⟨c,hc⟩ := H.connected _ (project E ρ a).property
        change ρ E.e a = c • (1:A) at hc
        exact ⟨c • x,by rw [freeRep_tmul,hc,TensorProduct.smul_tmul]⟩
    intro z
    obtain ⟨x,hx⟩ := h z.val
    exact ⟨x,Subtype.ext (by rw [freeUnit_apply,hx,z.property _,E.eps,one_smul])⟩

def freeUnitEquiv : W ≃ₗ[k] invSpace (freeRep ρ W) :=
  LinearEquiv.ofBijective _ (freeUnit_bijective H W)

end RightAction
end Divisibility.InvariantHomology
