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
Change of rings on the balanced tensor product, including the augmentation.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Rebalance

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology.Outside
open Module LinearMap TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
universe u v

set_option warn.classDefReducibility false
attribute [local instance low] coeffCommutes tensModule envModule wordModule
variable (k : Type u) {D A : Type v} [Field k] [CommRing D] [Algebra k D]
  [Ring A] [Algebra k A] [Algebra D A] [IsScalarTower k D A]
local notation "T" => A ⊗[k] Aᵐᵒᵖ
local notation "C" => D ⊗[k] D
local notation "P" => RelWord k D D
local notation "Q" => RelWord k D A
local notation "π" => Bar.pair (A ⊗[k] Aᵐᵒᵖ) k
attribute [local instance low] coefficientModule coefficientComm
attribute [local instance high] pairModule

variable (D A) in
def takeEndsK (n : ℕ) (u : A) : Q n →ₗ[k] A ⊗[C] (P n) where
  toFun := takeEnds k D A n u
  map_add' := map_add _
  map_smul' c x := by
    have h₀ : algebraMap k C c • x = c • x := by
      change outside k D A (algebraMap k C c) • x = _
      rw [AlgHom.commutes,IsScalarTower.algebraMap_smul]
    have h₁ (z : A ⊗[C] (P n)) : algebraMap k C c • z = c • z := by
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => rw [smul_add,smul_add,ha,hb]
      | tmul a b =>
        rw [TensorProduct.smul_tmul',coefficient_smul,AlgHom.commutes,
          IsScalarTower.algebraMap_smul,TensorProduct.smul_tmul']
    change takeEnds k D A n u (c • x) = c • takeEnds k D A n u x
    rw [← h₀,map_smul,h₁]

variable (D A) in
def remove (n : ℕ) : A →ₗ[k] Q n →ₗ[k] A ⊗[C] (P n) where
  toFun := takeEndsK k D A n
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change takeEnds k D A n (x+y) z = takeEnds k D A n x z + takeEnds k D A n y z
    induction z using via_extension k D A n with
    | add a b ha hb => simp only [map_add,ha,hb,add_add_add_comm]
    | pure t z => rw [takeEnds_pure,takeEnds_pure,takeEnds_pure,smul_add,TensorProduct.add_tmul]
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    change takeEnds k D A n (c • x) z = c • takeEnds k D A n x z
    induction z using via_extension k D A n with
    | add a b ha hb => simp only [map_add,ha,hb,smul_add]
    | pure t z => rw [takeEnds_pure,takeEnds_pure,← smul_comm c,TensorProduct.smul_tmul']

variable (D A) in
def recoverTensor (n : ℕ) : Tens k T A (Q n) →ₗ[k] A ⊗[C] (P n) :=
  (bal k T A (Q n)).liftQ (TensorProduct.lift (remove k D A n)) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,t,x,rfl⟩
    rw [SetLike.mem_coe,mem_ker,map_sub,TensorProduct.lift.tmul,TensorProduct.lift.tmul,
      sub_eq_zero]
    change takeEnds k D A n (MulOpposite.op t • u) x = takeEnds k D A n u (t • x)
    induction x using via_extension k D A n with
    | add a b ha hb => simp only [smul_add,map_add,ha,hb]
    | pure a y => rw [takeEnds_pure,← mul_smul,← mul_smul,takeEnds_pure,MulOpposite.op_mul])

theorem recoverTensor_pair (n : ℕ) (u : A) (x : Q n) :
    recoverTensor k D A n (π u x) = takeEnds k D A n u x := by
  unfold recoverTensor Bar.pair
  rw [Submodule.mkQ_apply,Submodule.liftQ_apply,TensorProduct.lift.tmul]
  rfl

theorem recover_change (n : ℕ) (x : A ⊗[C] (P n)) :
    recoverTensor k D A n (changeTensor k D A n x) = x := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | tmul u x =>
    rw [changeTensor_tmul,recoverTensor_pair,← one_smul T (place k D A n x),takeEnds_pure,
      MulOpposite.op_one,one_smul]

theorem change_recover (n : ℕ) (z : Tens k T A (Q n)) :
    changeTensor k D A n (recoverTensor k D A n z) = z := by
  induction z using pairs_induction k with
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | pure u x =>
    rw [recoverTensor_pair]
    induction x using via_extension k D A n with
    | add a b ha hb => rw [map_add,map_add,ha,hb,pair_add]
    | pure t x => rw [takeEnds_pure,changeTensor_tmul,pair_balance]

variable (D A) in
theorem change_bijective (n : ℕ) : Function.Bijective (changeTensor k D A n) :=
  ⟨Function.LeftInverse.injective (recover_change k n),
    Function.RightInverse.surjective (change_recover k n)⟩

end Divisibility.InvariantHomology.Outside
