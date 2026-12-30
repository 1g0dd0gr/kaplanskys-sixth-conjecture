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

public import LeanK6.ColoredSpheres.RelativeHomology.Supported

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
The tensor maps give an invariant interval and five invariant edge
values. Their identification uses pullback of the compatible chamber primitive.
-/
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

variable (ξ : Dual k (Payload k B 3))

def interval (e a b c : B) : k := ξ (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c)))

def Reversed : Prop :=
  ∀ x : Payload k B 3, x ∈ invSpace (tensorAct τ 3) → ξ x = -ξ (peel k B 2 x)

def UnitSlots : Prop :=
  ∀ a b c : B, interval ξ 1 a b c = 0 ∧ interval ξ a 1 b c = 0 ∧
      interval ξ a b 1 c = 0 ∧ interval ξ a b c 1 = 0

def CornerValues (w : Payload k B 4) : Prop :=
  ∃ x y z t u : k, ξ (face k B 3 0 w) = t-z ∧ ξ (face k B 3 1 w) = u-x ∧
    ξ (face k B 3 2 w) = z-y ∧ ξ (face k B 3 3 w) = t-u ∧ ξ (lastFace k B 3 w) = y-x

theorem corner_vanish (w : Payload k B 4) (h : CornerValues ξ w) : ξ (b₄ k B w) = 0 := by
  obtain ⟨x,y,z,t,u,H₁,H₂,H₃,H₄,H₅⟩ := h
  rw [faces₄]
  simp only [LinearMap.add_apply, LinearMap.sub_apply,map_add,map_sub]
  erw [H₁,H₂,H₃,H₄,H₅]
  exact pentagon_difference x y z t u

theorem interval_eval (e a b c d : B) :
    ξ (b₄ k B (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d))))) =
      hhValue (interval ξ) e a b c d := by
  rw [b₄_apply,map_add,map_sub,map_add,map_sub]
  rfl

variable (E : Integral k J) [FiniteDimensional k J] [CharZero k]
variable (hs : Function.Involutive (antipode k (A:=J))) (hm : MultActionCompat τ)
variable (hξ : ξ.comp (tensorAct τ 3 E.e) = ξ)

include hξ in
omit [FiniteDimensional k J] [CharZero k] in
theorem average_reading (w : Payload k B 3) :
    ξ (tensorAct τ 3 E.e w) = ξ w := LinearMap.congr_fun hξ w

include hs hξ in
theorem reverse_all (rev : Reversed τ ξ) (a b c d : B) :
    interval ξ a b c d = -interval ξ d a b c := by
  let x : Payload k B 3 := a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d))
  have h := rev _ (average_mem E (tensorAct τ 3) x)
  erw [peel_average τ E hs 2,average_reading τ ξ E hξ,average_reading τ ξ E hξ] at h
  dsimp only [x] at h
  erw [rot₃_apply] at h
  exact h

include hs hm hξ in
theorem averaged_corners (w : Payload k B 4) (h : CornerValues ξ (tensorAct τ 4 E.e w)) :
    ξ (b₄ k B w) = 0 := by
  have hp := corner_vanish ξ _ h
  rw [show b₄ k B (tensorAct τ 4 E.e w) = tensorAct τ 3 E.e (b₄ k B w) from
    LinearMap.congr_fun (average₄ τ E hs hm).symm w,average_reading τ ξ E hξ] at hp
  exact hp

end LeanK6.PeriodMaps.Unpack

