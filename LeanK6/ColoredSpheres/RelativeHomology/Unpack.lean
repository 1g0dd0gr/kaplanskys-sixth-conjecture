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

public import LeanK6.ColoredSpheres.RelativeHomology.Fold

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Explicit chain-level identification after tensoring the unnormalized
bar resolution over B⊗Bᵒᵖ, in every positive Hochschild degree. -/
noncomputable section
open Module TensorProduct LinearMap
namespace LeanK6.PeriodMaps.Unpack
open LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5000
universe u v
variable (k : Type u) (B : Type v) [Field k] [Ring B] [Algebra k B]

def close (n : ℕ) : Payload k B n →ₗ[k] Word k B (n+2) :=
  ((TensorProduct.mk k B (Payload k B (n+1))) 1).comp
    ((peel k B n).symm.toLinearMap.comp ((TensorProduct.mk k B (Payload k B n)) 1))

theorem close_apply (n : ℕ) (x : Payload k B n) : close k B n x = ended k n 1 x 1 := rfl

def fromPayload (n : ℕ) : Payload k B (n+1) →ₗ[k] Chains k B (n+1) :=
  (bal k (B ⊗[k] Bᵐᵒᵖ) B (Word k B (n+2))).mkQ.comp ((close k B n).lTensor B)

theorem fromPayload_apply (n : ℕ) (u : B) (x : Payload k B n) :
    fromPayload k B n (u ⊗ₜ[k] x) =
      (bal k _ _ _).mkQ (u ⊗ₜ[k] ended k n 1 x 1) := by
  rw [fromPayload,comp_apply,lTensor_tmul,close_apply]

theorem to_from (n : ℕ) (x : Payload k B (n+1)) :
    toPayload k B n (fromPayload k B n x) = x := by
  change B ⊗[k] Payload k B n at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul u z => rw [fromPayload_apply,toPayload_apply,mul_one,one_mul]

theorem from_to (n : ℕ) (x : Chains k B (n+1)) :
    fromPayload k B n (toPayload k B n x) = x := by
  obtain ⟨x,rfl⟩ := (bal k _ _ _).mkQ_surjective x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul u w =>
    induction w using ended_induction k n with
    | h₀ => simp
    | ha x y hx hy => simp only [tmul_add,map_add,hx,hy]
    | hp a x d => rw [toPayload_apply,fromPayload_apply,← reduce k n u a x d]

def unpack (n : ℕ) : Chains k B (n+1) ≃ₗ[k] Payload k B (n+1) where
  toLinearMap := toPayload k B n
  invFun := fromPayload k B n
  left_inv := from_to k B n
  right_inv := to_from k B n

def pack (n : ℕ) : Payload k B (n+1) ≃ₗ[k] Chains k B (n+1) :=
  (unpack k B n).symm

theorem pack_apply (n : ℕ) (u : B) (x : Payload k B n) :
    pack k B n (u ⊗ₜ[k] x) = (bal k _ _ _).mkQ (u ⊗ₜ[k] ended k n 1 x 1) :=
  fromPayload_apply k B n u x

theorem unpack_apply (n : ℕ) (u a : B) (x : Payload k B n) (d : B) :
    unpack k B n ((bal k _ _ _).mkQ (u ⊗ₜ[k] ended k n a x d)) =
      (d * (u*a)) ⊗ₜ[k] x := toPayload_apply k n u a x d

end LeanK6.PeriodMaps.Unpack

