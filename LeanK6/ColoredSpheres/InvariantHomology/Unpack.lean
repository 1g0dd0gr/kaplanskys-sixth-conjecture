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
The relative bar complex is the extended central bar complex, for any central algebra.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.PureEnds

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

attribute [local instance low] envModule wordModule
variable (k : Type u) {D A : Type v} [Field k] [CommRing D] [Algebra k D]
  [Ring A] [Algebra k A] [Algebra D A] [IsScalarTower k D A]
local notation "T" => A ⊗[k] Aᵐᵒᵖ
local notation "C" => D ⊗[k] D
local notation "P" => RelWord k D D
local notation "Q" => RelWord k D A

theorem towerT : IsScalarTower k C T :=
  IsScalarTower.of_algebraMap_smul fun c x => by
    change outside k D A (algebraMap k C c) • x = _
    rw [AlgHom.commutes,IsScalarTower.algebraMap_smul]

theorem towerP (n : ℕ) : IsScalarTower k C (P n) :=
  IsScalarTower.of_algebraMap_smul fun c x => by
    change outside k D D (algebraMap k C c) • x = _
    rw [AlgHom.commutes,IsScalarTower.algebraMap_smul]

attribute [local instance low] towerT towerP

variable (D A) in
def extractLast : ∀ n, (tail k D A n).V →ₗ[k] A ⊗[k] (tail k D D n).V
  | 0 => ((Algebra.linearMap k D).lTensor A).comp (TensorProduct.rid k A).symm.toLinearMap
  | n+1 => (TensorProduct.leftComm k D A _).toLinearMap.comp ((extractLast n).lTensor D)

theorem extract_segment (n : ℕ) (w : Fin n → D) (b : A) :
    extractLast k D A n (segment k n w b) = b ⊗ₜ[k] segment k n w (1:D) := by
  induction n with
  | zero =>
    change (Algebra.linearMap k D).lTensor A ((TensorProduct.rid k A).symm b) = b ⊗ₜ[k] (1:D)
    rw [TensorProduct.rid_symm_apply,LinearMap.lTensor_tmul,Algebra.linearMap_apply,map_one]
  | succ n ih =>
    rw [extractLast,segment,segment,LinearMap.comp_apply,LinearMap.lTensor_tmul,ih,
      LinearEquiv.coe_toLinearMap,TensorProduct.leftComm_tmul]

variable (D A) in
def insertOne (n : ℕ) : (tail k D D n).V →ₗ[k] P (n+1) :=
  TensorProduct.mk k D _ 1

variable (D A) in
def unpackPos (n : ℕ) : A ⊗[k] (tail k D A n).V →ₗ[k] T ⊗[C] (P (n+1)) :=
  TensorProduct.lift (LinearMap.mk₂ k (fun (t : T) (p : P (n+1)) => t ⊗ₜ[C] p)
      (fun x y z => TensorProduct.add_tmul x y z)
      (fun c x y => (TensorProduct.smul_tmul' c x y).symm)
      (fun x y z => TensorProduct.tmul_add x y z)
      (fun c x y => TensorProduct.tmul_smul c x y)) ∘ₗ
  TensorProduct.map (LinearMap.lTensor A (MulOpposite.opLinearEquiv k).toLinearMap)
    (insertOne k D n) ∘ₗ
  (TensorProduct.assoc k A A _).symm.toLinearMap ∘ₗ
  (extractLast k D A n).lTensor A

theorem unpackPos_row (n : ℕ) (w : Fin n → D) (a b : A) :
    unpackPos k D A n (a ⊗ₜ[k] segment k n w b) =
      (a ⊗ₜ[k] MulOpposite.op b) ⊗ₜ[C] row k (n+1) w (1:D) 1 := by
  rw [unpackPos,row,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearMap.lTensor_tmul,extract_segment,
    LinearEquiv.coe_toLinearMap,TensorProduct.assoc_symm_tmul,
    TensorProduct.map_tmul,LinearMap.lTensor_tmul,TensorProduct.lift.tmul]
  rfl

variable (D A) in
def unpackZero : Q 0 →+ T ⊗[C] (P 0) := by
  let : Module D (T ⊗[C] (P 0)) := Module.compHom _ (algebraMap D C)
  let w : Fin 0 → D := fun _ => 0
  let x := row k 0 w (1:D) 1
  refine AddMonoidHom.mk' (TensorProduct.lift (LinearMap.mk₂ D (fun (a b : A) =>
    (a ⊗ₜ[k] MulOpposite.op b) ⊗ₜ[C] x) ?_ ?_ ?_ ?_)) (map_add _)
  · intro a b c
    rw [TensorProduct.add_tmul,TensorProduct.add_tmul]
  · intro r a b
    change _ = (r ⊗ₜ[k] (1:D)) • ((a ⊗ₜ[k] MulOpposite.op b) ⊗ₜ[C] x)
    rw [TensorProduct.smul_tmul',env_tmul,one_smul]
  · intro a b c
    rw [MulOpposite.op_add,TensorProduct.tmul_add,TensorProduct.add_tmul]
  · intro r a b
    change _ = (r ⊗ₜ[k] (1:D)) • ((a ⊗ₜ[k] MulOpposite.op b) ⊗ₜ[C] x)
    have h : (r ⊗ₜ[k] (1:D)) • x = ((1:D) ⊗ₜ[k] r) • x := by
      rw [show x = row k 0 w (1:D) 1 from rfl,central_row,central_row]
      change r ⊗ₜ[D] (1:D) = (1:D) ⊗ₜ[D] r
      simpa only [smul_eq_mul,mul_one] using TensorProduct.smul_tmul (R:=D) r (1:D) (1:D)
    rw [← TensorProduct.tmul_smul,h,← TensorProduct.smul_tmul,env_tmul,one_smul]

variable (D A) in
def unpack : ∀ n, Q n →+ T ⊗[C] (P n)
  | 0 => unpackZero k D A
  | n+1 => (unpackPos k D A n).toAddMonoidHom

theorem unpack_row (n : ℕ) (w : Fin (n-1) → D) (a b : A) :
    unpack k D A n (row k n w a b) = (a ⊗ₜ[k] MulOpposite.op b) ⊗ₜ[C] row k n w (1:D) 1 := by
  cases n with
  | zero => rfl
  | succ n => exact unpackPos_row k n w a b

theorem unpack_extend (n : ℕ) (z : T ⊗[C] (P n)) :
    unpack k D A n (extendBar k D A n z) = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul t x =>
    induction t using TensorProduct.inductionOn with
    | add t u ht hu => rw [TensorProduct.add_tmul,map_add,map_add,ht,hu]
    | tmul a b =>
      induction x using row_induction k n with
      | add x y hx hy => rw [TensorProduct.tmul_add,map_add,map_add,hx,hy]
      | pure w r s =>
        rw [show b = MulOpposite.op b.unop from rfl,extend_row,unpack_row,← env_tmul,
          TensorProduct.smul_tmul,central_row]

theorem extend_unpack (n : ℕ) (x : Q n) :
    extendBar k D A n (unpack k D A n x) = x := by
  induction x using row_induction k n with
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | pure w a b => rw [unpack_row,extend_row,one_smul,one_smul]

variable (D A) in
theorem extension_bijective (n : ℕ) : Function.Bijective (extendBar k D A n) :=
  ⟨Function.LeftInverse.injective (unpack_extend k n),
    Function.RightInverse.surjective (extend_unpack k n)⟩

end Divisibility.InvariantHomology.Outside
