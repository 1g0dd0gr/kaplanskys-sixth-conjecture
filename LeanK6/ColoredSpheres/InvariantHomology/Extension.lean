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
Extending the bar resolution by the enveloping algebra. Exactness from flatness over the center.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Unpack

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

variable (R B) in
def contractBar (n : ℕ) : RelWord k R B n →ₗ[C] T ⊗[C] RelWord k R R n :=
  (LinearEquiv.ofBijective _ (extension_bijective k R B n)).symm.toLinearMap

theorem contract_extend (n : ℕ) (x : T ⊗[C] RelWord k R R n) :
    contractBar k R B n (extendBar k R B n x) = x :=
  (LinearEquiv.ofBijective _ (extension_bijective k R B n)).symm_apply_apply x

variable {ι : Type*} [Fintype ι] (e : Basis ι R B)

include e in
theorem rel_exact_by_flat (n : ℕ) : range (relD k R B (n+1)) = ker (relD k R B n) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact relRaw_zero₂ n x
  · intro x hx
    rw [mem_ker] at hx
    obtain ⟨z,rfl⟩ := (extension_bijective k R B (n+1)).2 x
    rw [extendBar_d] at hx
    have hh := (extension_bijective k R B n).1 (hx.trans (map_zero _).symm)
    obtain ⟨w,hw⟩ := (exact_extension k e n z).mp hh
    exact ⟨extendBar k R B (n+2) w,(extendBar_d k (n+1) w).trans (congrArg _ hw)⟩

end Divisibility.InvariantHomology.Outside
