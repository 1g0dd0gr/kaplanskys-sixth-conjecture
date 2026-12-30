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
The coefficient form of change of rings from the center to the enveloping algebra.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Extension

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

variable (D A) in
@[instance_reducible] def coefficientModule : Module C A :=
  Module.compHom A (Algebra.TensorProduct.lmul' k (S:=D)).toRingHom

attribute [local instance low] coefficientModule

omit [Algebra k A] [IsScalarTower k D A] in
theorem coefficient_smul (c : C) (u : A) : c • u = Algebra.TensorProduct.lmul' k c • u := rfl

omit [Algebra k A] [IsScalarTower k D A] in
theorem coefficientComm {R : Type*} [CommRing R] [Module R A]
    [SMulCommClass D R A] : SMulCommClass C R A :=
  ⟨fun c r x => smul_comm (Algebra.TensorProduct.lmul' k c) r x⟩

attribute [local instance low] coefficientComm

theorem coefficient_action (c : C) (u : A) : MulOpposite.op (outside k D A c) • u = c • u := by
  rw [coefficient_smul]
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,MulOpposite.op_add,add_smul,hx,hy]
  | tmul x y =>
    rw [outside,Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.lmul'_apply_tmul]
    change MulOpposite.op (algebraMap D A x ⊗ₜ[k] MulOpposite.op (algebraMap D A y)) • u =
      (x * y) • u
    rw [coeff_act,← Algebra.commutes,← Algebra.smul_def,← Algebra.smul_def,mul_smul,smul_comm]

variable (D A) in
@[instance_reducible] def pairModule (n : ℕ) : Module C (Tens k T A (Q n)) :=
  Module.compHom (Tens k T A (Q n)) (Algebra.TensorProduct.lmul' k (S:=D)).toRingHom

attribute [local instance high] pairModule

variable (D A) in
def changeTensor (n : ℕ) : A ⊗[C] (P n) →ₗ[C] Tens k T A (Q n) := by
  refine TensorProduct.lift (LinearMap.mk₂ C (fun (u : A) (x : P n) =>
    π u (place k D A n x)) ?_ ?_ ?_ ?_)
  · intro x y z
    unfold Bar.pair
    rw [TensorProduct.add_tmul,map_add]
  · intro c u x
    exact pair_smul k T (Algebra.TensorProduct.lmul' k c) u _
  · intro u x y
    unfold Bar.pair
    rw [map_add,TensorProduct.tmul_add,map_add]
  · intro c u x
    rw [map_smul]
    change π u (outside k D A c • place k D A n x) = _
    rw [← pair_balance,coefficient_action]
    exact pair_smul k T (Algebra.TensorProduct.lmul' k c) u _

theorem changeTensor_tmul (n : ℕ) (u : A) (x : P n) :
    changeTensor k D A n (u ⊗ₜ[C] x) = π u (place k D A n x) := by
  rw [changeTensor,TensorProduct.lift.tmul]
  rfl

/-- A ⊗[T] (T ⊗[C] P) → A ⊗[C] P before balancing over T. -/
def moveEnds (n : ℕ) (u : A) : T ⊗[C] (P n) →ₗ[C] A ⊗[C] (P n) :=
  TensorProduct.lift (LinearMap.mk₂ C (fun (t : T) (x : P n) => (MulOpposite.op t • u) ⊗ₜ[C] x)
    (fun t s x => by rw [MulOpposite.op_add,add_smul,TensorProduct.add_tmul])
    (by
      intro c t x
      rw [env_smul,← central,MulOpposite.op_mul,mul_smul,coefficient_action,TensorProduct.smul_tmul'])
    (fun t x y => TensorProduct.tmul_add _ _ _)
    (fun t c x => TensorProduct.tmul_smul _ _ _))

theorem moveEnds_tmul (n : ℕ) (u : A) (t : T) (x : P n) :
    moveEnds k n u (t ⊗ₜ[C] x) = (MulOpposite.op t • u) ⊗ₜ[C] x := by
  rw [moveEnds,TensorProduct.lift.tmul]
  rfl


variable (D A) in
def takeEnds (n : ℕ) (u : A) : Q n →ₗ[C] A ⊗[C] (P n) :=
  (moveEnds k n u).comp (contractBar k D A n)

theorem takeEnds_pure (n : ℕ) (u : A) (t : T) (x : P n) :
    takeEnds k D A n u (t • place k D A n x) = (MulOpposite.op t • u) ⊗ₜ[C] x := by
  rw [takeEnds,comp_apply,← extendBar_tmul,contract_extend,moveEnds_tmul]

variable (D A) in
theorem via_extension (n : ℕ) {M : Q n → Prop}
    (pure : ∀ t : T, ∀ x : P n, M (t • place k D A n x))
    (add : ∀ x y, M x → M y → M (x+y)) (z : Q n) : M z := by
  obtain ⟨x,rfl⟩ := (extension_bijective k D A n).2 z
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  | tmul t x => rw [extendBar_tmul]; exact pure t x

end Divisibility.InvariantHomology.Outside
