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
Extending the bar resolution by the enveloping algebra. Tensor both ends over the center.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Ends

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

variable (k : Type u) {R B : Type v} [Field k] [CommRing R] [Algebra k R]
  [Ring B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
local notation "T" => B ⊗[k] Bᵐᵒᵖ
local notation "C" => R ⊗[k] R

attribute [local instance low] envModule wordModule
variable {A E : Type v} [Ring A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  [Ring E] [Algebra k E] [Algebra R E] [IsScalarTower k R E]

variable (R B) in
def place (n : ℕ) : RelWord k R R n →ₗ[C] RelWord k R B n :=
  endsC k (Algebra.linearMap R B) (Algebra.linearMap R B) n

variable (R B) in
def extendBar (n : ℕ) : T ⊗[C] RelWord k R R n →ₗ[C] RelWord k R B n :=
  TensorProduct.lift (LinearMap.mk₂ C (fun (t : T) (x : RelWord k R R n) =>
    t • place k R B n x)
    (fun t u x => add_smul _ _ _)
    (by
      intro r t x
      rw [env_smul,mul_smul]
      rfl)
    (fun t x y => by rw [map_add,smul_add])
    (by
      intro r t x
      rw [map_smul]
      change t • outside k R B r • place k R B n x = outside k R B r • t • place k R B n x
      rw [← mul_smul,← mul_smul,central]))

theorem extendBar_tmul (n : ℕ) (t : T) (x : RelWord k R R n) :
    extendBar k R B n (t ⊗ₜ[C] x) = t • place k R B n x := by
  rw [extendBar,TensorProduct.lift.tmul]
  rfl

theorem extendBar_d (n : ℕ) (x : T ⊗[C] RelWord k R R (n+1)) :
    relD k R B n (extendBar k R B (n+1) x) =
    extendBar k R B n ((centralD k R R n).lTensor T x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul t x =>
    rw [extendBar_tmul,map_smul,lTensor_tmul,extendBar_tmul]
    exact congrArg (fun z : RelWord k R B n => t • z)
      (ends_d k (Algebra.linearMap R B) (Algebra.linearMap R B) n x)

end Divisibility.InvariantHomology.Outside
