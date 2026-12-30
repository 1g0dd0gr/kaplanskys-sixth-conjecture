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

public import LeanK6.ColoredSpheres.RelativeHomology.PairTurn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! The two adjacent full twists and the two complementary three-chain
brackets, with the associativity maps made explicit. -/
noncomputable section
open Module TensorProduct LinearMap HopfAlgebra Coalgebra
namespace LeanK6.PeriodMaps.Unpack
open LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5000
universe u v
variable {k : Type u} {B : Type v} [Field k] [Ring B] [Algebra k B]
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres Braid.RibbonOperators InvariantIntegral
variable {J : Type*} [Ring J] [HopfAlgebra k J] (τ : J →ₐ[k] Module.End k B)
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid
variable {n : ℕ} {d : Fin n → ℕ} (σ : J ≃ₐ[k] SplitAlg k d)
variable (T : LeanK6.ColoredSpheres.Braid.Crossing k J)
  (hs : Function.Involutive (antipode k (A:=J))) (hm : MultActionCompat τ)
  (ht : τ T.curl = 1)
local notation "S" => antipode k (A:=J)

variable {X : Type*} [AddCommGroup X] [Module k X]

def turnFirst (X : Type*) [AddCommGroup X] [Module k X] : Module.End k (B ⊗[k] (B ⊗[k] X)) :=
  let α := TensorProduct.assoc k B B X
  α.toLinearMap.comp (((T.fullTurn τ τ).toLinearMap.rTensor X).comp α.symm.toLinearMap)

theorem turnFirst_join (y : (B ⊗[k] B) ⊗[k] X) :
    turnFirst τ T X (TensorProduct.assoc k B B X y) =
      TensorProduct.assoc k B B X ((T.fullTurn τ τ).toLinearMap.rTensor X y) := by
  simp only [turnFirst, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

theorem turnFirst_apply (a b : B) (x : X) :
    turnFirst τ T X (a ⊗ₜ[k] (b ⊗ₜ[k] x)) =
      TensorProduct.assoc k B B X (T.fullTurn τ τ (a ⊗ₜ[k] b) ⊗ₜ[k] x) := by
  rw [← TensorProduct.assoc_tmul,turnFirst_join,LinearMap.rTensor_tmul,LinearEquiv.coe_coe]

def first4 : Module.End k (Payload k B 3) :=
  turnFirst τ T (B ⊗[k] B)

def second4 : Module.End k (Payload k B 3) :=
  (turnFirst τ T B).lTensor B

def actAt (b : Bool) : Module.End k (Payload k B 3) :=
  if b then first4 τ T else second4 τ T

variable (k B)

def terminal : Payload k B 3 →ₗ[k] Payload k B 2 :=
  face k B 2 0 + face k B 2 2

def initial : Payload k B 3 →ₗ[k] Payload k B 2 :=
  face k B 2 1 + lastFace k B 2

def bracket (b : Bool) : Payload k B 3 →ₗ[k] Payload k B 2 :=
  if b then terminal k B else initial k B

theorem difference : b₃ k B = terminal k B - initial k B := by
  rw [faces₃,terminal,initial]
  abel

variable {k B}

theorem rot₂_apply (a b c : B) :
    peel k B 1 (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = c ⊗ₜ[k] (a ⊗ₜ[k] b) := by
  have h := LinearEquiv.apply_symm_apply (peel k B 1) (c ⊗ₜ[k] (a ⊗ₜ[k] b))
  change peel k B 1 (sealedEnd k 1 (a ⊗ₜ[k] b) c) = _ at h
  rw [seal_next,seal_zero] at h
  exact h

theorem initial_rot (z : Payload k B 3) :
    initial k B (peel k B 2 z) = peel k B 1 (terminal k B z) := by
  have eq : (initial k B).comp (peel k B 2).toLinearMap =
      (peel k B 1).toLinearMap.comp (terminal k B) := by
    apply ext₃
    intro a b c e
    change initial k B (peel k B 2 (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] e)))) =
      peel k B 1 (terminal k B (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] e))))
    rw [initial,terminal,LinearMap.add_apply,LinearMap.add_apply,map_add]
    erw [rot₃_apply,slot₃_1,wrap₃]
  exact LinearMap.congr_fun eq z

theorem rotated_pair (u : B ⊗[k] B) (v e : B) :
    peel k B 2 (TensorProduct.assoc k B B (B ⊗[k] B) (u ⊗ₜ[k] (v ⊗ₜ[k] e))) =
      e ⊗ₜ[k] TensorProduct.assoc k B B B (u ⊗ₜ[k] v) := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.add_tmul,TensorProduct.tmul_add,map_add,hx,hy]
  | tmul a b => rw [TensorProduct.assoc_tmul,TensorProduct.assoc_tmul,rot₃_apply]

theorem second_rot (z : Payload k B 3) :
    second4 τ T (peel k B 2 z) = peel k B 2 (first4 τ T z) := by
  have eq : (second4 τ T).comp (peel k B 2).toLinearMap =
      (peel k B 2).toLinearMap.comp (first4 τ T) := by
    apply ext₃
    intro a b c e
    change (turnFirst τ T B).lTensor B (peel k B 2 (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] e)))) =
      peel k B 2 (turnFirst τ T (B ⊗[k] B) (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] e))))
    erw [rot₃_apply,LinearMap.lTensor_tmul,turnFirst_apply,turnFirst_apply,rotated_pair]
    rfl
  exact LinearMap.congr_fun eq z

end LeanK6.PeriodMaps.Unpack

