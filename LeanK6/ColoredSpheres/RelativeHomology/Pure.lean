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

public import LeanK6.ColoredSpheres.RelativeHomology.Unpack

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Pure tensors as representatives in the ordinary bar resolution,
including the explicit identification after moving the last factor
next to the coefficient. -/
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

def coeff (n : ℕ) (u : B) : Payload k B (n+2) →ₗ[k] Chains k B (n+1) :=
  (bal k (B ⊗[k] Bᵐᵒᵖ) B (Word k B (n+2))).mkQ.comp
    (TensorProduct.mk k B (Word k B (n+2)) u)

def boundary (n : ℕ) : Chains k B (n+1) →ₗ[k] Chains k B n :=
  tens k B (differential k B (n+1))

theorem boundary_coeff (n : ℕ) (u : B) (y : Payload k B (n+3)) :
    boundary k B (n+1) (coeff k B (n+1) u y) =
      coeff k B n u (raw k B (n+2) y) :=
  tens_pure (differential k B (n+2)) u y

variable {B}
def sealedEnd (n : ℕ) (x : Payload k B n) (d : B) : Payload k B (n+1) :=
  (peel k B n).symm (d ⊗ₜ[k] x)

theorem seal_zero (a d : B) : sealedEnd k 0 a d = (a ⊗ₜ[k] d : B ⊗[k] B) := rfl

theorem seal_next (n : ℕ) (a : B) (x : Payload k B n) (d : B) :
    sealedEnd k (n+1) (a ⊗ₜ[k] x) d = a ⊗ₜ[k] sealedEnd k n x d := by
  apply (peel k B (n+1)).injective
  rw [peel_next,sealedEnd,sealedEnd,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
    TensorProduct.leftComm_tmul]

theorem pack_sealed (n : ℕ) (u : B) (x : Payload k B n) :
    pack k B n (u ⊗ₜ[k] x) = coeff k B n u ((1:B) ⊗ₜ[k] sealedEnd k n x 1) :=
  pack_apply k B n u x

theorem unpack_sealed (n : ℕ) (u a : B) (x : Payload k B n) (d : B) :
    unpack k B n (coeff k B n u (a ⊗ₜ[k] sealedEnd k n x d)) = (d*(u*a)) ⊗ₜ[k] x :=
  unpack_apply k B n u a x d

theorem unpack₂ (u x a b y : B) :
    unpack k B 1 (coeff k B 1 u (x ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] y)))) =
      (y*(u*x)) ⊗ₜ[k] (a ⊗ₜ[k] b) := by
  have h := unpack_sealed k 1 u x (a ⊗ₜ[k] b) y
  rw [seal_next,seal_zero] at h
  exact h

theorem unpack₃ (u x a b c y : B) :
    unpack k B 2 (coeff k B 2 u (x ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] y))))) =
      (y*(u*x)) ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c)) := by
  have h := unpack_sealed k 2 u x (a ⊗ₜ[k] (b ⊗ₜ[k] c)) y
  rw [seal_next,seal_next,seal_zero] at h
  exact h

end LeanK6.PeriodMaps.Unpack

