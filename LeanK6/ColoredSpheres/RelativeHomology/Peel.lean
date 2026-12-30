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

public import LeanK6.ColoredSpheres.BarComplex.Homology

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Move the final factor of an ordinary bar word to the front, so
that tensoring with the coefficient module can be computed without
discarding either bimodule action. -/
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

abbrev Payload (n : ℕ) := (term k B n).V

def peel : ∀ n, Payload k B (n+1) ≃ₗ[k] B ⊗[k] Payload k B n
  | 0 => TensorProduct.comm k B B
  | n+1 => ((peel n).lTensor B).trans (TensorProduct.leftComm k B B (Payload k B n))

variable {B}
theorem peel_zero (a b : B) : peel k B 0 (a ⊗ₜ[k] b) = b ⊗ₜ[k] a := rfl

theorem peel_next (n : ℕ) (a : B) (z : Payload k B (n+1)) :
    peel k B (n+1) (a ⊗ₜ[k] z) =
      TensorProduct.leftComm k B B (Payload k B n) (a ⊗ₜ[k] peel k B n z) := by
  rw [peel,LinearEquiv.trans_apply,LinearEquiv.lTensor_tmul]

theorem move_right (n : ℕ) (b : B) (z : Payload k B (n+1)) :
    peel k B n ((term k B (n+1)).R (MulOpposite.op b) z) =
      (LinearMap.mulRight k b).rTensor (Payload k B n) (peel k B n z) := by
  induction n with
  | zero =>
    change B ⊗[k] B at z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a d =>
      rw [term_right,peel_zero,peel_zero,LinearMap.rTensor_tmul]
      rfl
  | succ n ih =>
    change B ⊗[k] Payload k B (n+1) at z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a d =>
      rw [term_right,peel_next,peel_next,ih]
      generalize peel k B n d = t
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add,tmul_add,hx,hy]
      | tmul x y => simp only [LinearMap.rTensor_tmul,TensorProduct.leftComm_tmul]

def ended (n : ℕ) (a : B) (x : Payload k B n) (d : B) : Word k B (n+2) :=
  a ⊗ₜ[k] (peel k B n).symm (d ⊗ₜ[k] x)

theorem ended_action (n : ℕ) (u v a : B) (x : Payload k B n) (d : B) :
    (u ⊗ₜ[k] MulOpposite.op v) • ended k n a x d = ended k n (u*a) x (d*v) := by
  rw [(term k B (n+2)).act,ended,term_right,term_left,ended]
  apply congrArg (fun y => (u*a) ⊗ₜ[k] y)
  apply (peel k B n).injective
  rw [move_right,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
    LinearMap.rTensor_tmul]
  rfl

theorem ended_induction (n : ℕ) (P : Word k B (n+2) → Prop)
    (h₀ : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hp : ∀ a x d, P (ended k n a x d)) (w : Word k B (n+2)) : P w := by
  change B ⊗[k] Payload k B (n+1) at w
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => exact ha x y hx hy
  | tmul a z =>
    obtain ⟨t,rfl⟩ := (peel k B n).symm.surjective z
    induction t using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add,tmul_add]
      exact ha _ _ hx hy
    | tmul d x => exact hp a x d

end LeanK6.PeriodMaps.Unpack

