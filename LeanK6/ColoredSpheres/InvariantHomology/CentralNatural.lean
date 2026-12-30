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
Localization on the ordinary bar resolution of the center, with the given coefficient.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.CentralTor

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
attribute [local instance low] coeffCommutes tensModule envModule wordModule coefficientModule coefficientComm
attribute [local instance high] pairModule
variable (k : Type u) {R B A : Type v} [Field k] [CommRing R] [Algebra k R]
  [Ring B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  [Ring A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  (j : B →ₐ[R] A)
  (D : Type v) [CommRing D] [Algebra k D] [Algebra R D] [Algebra D A]
  [IsScalarTower k R D] [IsScalarTower k D A] [IsScalarTower R D A]
local notation "C" => R ⊗[k] R
local notation "C'" => D ⊗[k] D
local notation "P" => RelWord k R R
local notation "P'" => RelWord k D D
local notation "T" => B ⊗[k] Bᵐᵒᵖ
local notation "T'" => A ⊗[k] Aᵐᵒᵖ
local notation "Q" => RelWord k R B
local notation "Q'" => RelWord k D A
local notation "η" => Algebra.ofId R D

variable (R) in
def centerAug : R ⊗[R] R →ₗ[R] D ⊗[D] D :=
  ((TensorProduct.lid D D).symm.toLinearMap.restrictScalars R).comp
    ((Algebra.linearMap R D).comp (TensorProduct.lid R R).toLinearMap)

omit [Algebra k R] [Algebra k D] [IsScalarTower k R D] in
variable (R) in
theorem centerAug_tmul (r s : R) :
    centerAug R D (r ⊗ₜ[R] s) = η r ⊗ₜ[D] η s := by
  apply (TensorProduct.lid D D).injective
  change (TensorProduct.lid D D) ((TensorProduct.lid D D).symm
    (η ((TensorProduct.lid R R) (r ⊗ₜ[R] s)))) = _
  rw [LinearEquiv.apply_symm_apply,TensorProduct.lid_tmul,TensorProduct.lid_tmul,
    smul_eq_mul,smul_eq_mul,map_mul]

local notation "F" => relMap k η D (centerAug R D) (centerAug_tmul R D)

theorem center_smul (n : ℕ) (r s : R) (x : P n) :
    F n ((r ⊗ₜ[k] s) • x) = (η r ⊗ₜ[k] η s) • F n x := by
  change F n (outside k R R (r ⊗ₜ[k] s) • x) =
    outside k D D (η r ⊗ₜ[k] η s) • F n x
  rw [map_smulₛₗ]
  refine congrArg (fun a => a • F n x) ?_
  change joint k η (outside k R R (r ⊗ₜ[k] s)) = _
  rw [joint_out,outside,outside,Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul]
  rfl

variable (R A) in
@[instance_reducible] def primModule (n : ℕ) : Module C (A ⊗[C'] (P' n)) :=
  Module.compHom _ (Algebra.TensorProduct.lmul' k (S:=R)).toRingHom

attribute [local instance high] primModule

def centerTensor (n : ℕ) : B ⊗[C] (P n) →ₗ[C] A ⊗[C'] (P' n) := by
  refine TensorProduct.lift (LinearMap.mk₂ C (fun (u : B) (x : P n) =>
    j u ⊗ₜ[C'] F n x) ?_ ?_ ?_ ?_)
  · intro u v x
    rw [map_add,TensorProduct.add_tmul]
  · intro c u x
    change j (Algebra.TensorProduct.lmul' k c • u) ⊗ₜ[C'] F n x =
      Algebra.TensorProduct.lmul' k c • (j u ⊗ₜ[C'] F n x)
    rw [map_smul,TensorProduct.smul_tmul']
  · intro u x y
    rw [map_add,TensorProduct.tmul_add]
  · intro c u x
    change j u ⊗ₜ[C'] F n (c • x) = Algebra.TensorProduct.lmul' k c • (j u ⊗ₜ[C'] F n x)
    induction c using TensorProduct.inductionOn with
    | add a b ha hb => simp only [add_smul,map_add,TensorProduct.tmul_add,ha,hb]
    | tmul r s =>
      rw [center_smul,← TensorProduct.smul_tmul,coefficient_smul,
        Algebra.TensorProduct.lmul'_apply_tmul,Algebra.TensorProduct.lmul'_apply_tmul,← map_mul]
      change (algebraMap R D (r*s) • j u) ⊗ₜ[C'] F n x = _
      rw [IsScalarTower.algebraMap_smul,TensorProduct.smul_tmul']

omit [Algebra k B] [IsScalarTower k R B] [Algebra k A] [IsScalarTower k R A]
    [IsScalarTower k D A] in
theorem centerTensor_tmul (n : ℕ) (u : B) (x : P n) :
    centerTensor k j D n (u ⊗ₜ[C] x) = j u ⊗ₜ[C'] F n x := by
  rw [centerTensor,TensorProduct.lift.tmul]
  rfl

def centerTerm (n : ℕ) : B ⊗[C] (P n) →ₗ[R] A ⊗[C'] (P' n) where
  toFun := centerTensor k j D n
  map_add' := map_add _
  map_smul' r z := by
    change centerTensor k j D n (r • z) = r • centerTensor k j D n z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
    | tmul u x => rw [TensorProduct.smul_tmul',centerTensor_tmul,centerTensor_tmul,map_smul,
        TensorProduct.smul_tmul']

omit [Algebra k B] [IsScalarTower k R B] [Algebra k A] [IsScalarTower k R A]
    [IsScalarTower k D A] in
theorem centerTerm_chain (n : ℕ) (z : B ⊗[C] (P (n+1))) :
    tensorBarD k D A R n (centerTerm k j D (n+1) z) =
    centerTerm k j D n (tensorBarD k R B R n z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul u x =>
    change (centralD k D D n).lTensor A (centerTensor k j D (n+1) (u ⊗ₜ[C] x)) =
      centerTensor k j D n ((centralD k R R n).lTensor B (u ⊗ₜ[C] x))
    rw [centerTensor_tmul,lTensor_tmul,lTensor_tmul,centerTensor_tmul]
    exact congrArg (fun y : P' n => j u ⊗ₜ[C'] y)
      (rel_chain k η D (centerAug R D) (centerAug_tmul R D) n x)

def centerTorMap (n : ℕ) : centralTor k R B R n →ₗ[R] centralTor k D A R n :=
  Complex.onH (X:=fun i => B ⊗[C] (P i)) (Y:=fun i => A ⊗[C'] (P' i))
    (tensorBarD k R B R) (tensorBarD k D A R)
    (centerTerm k j D) (centerTerm_chain k j D) n

end Divisibility.InvariantHomology.Outside
