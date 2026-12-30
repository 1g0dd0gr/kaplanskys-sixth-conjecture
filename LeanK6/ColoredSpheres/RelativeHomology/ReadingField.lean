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

public import LeanK6.ColoredSpheres.RelativeHomology.Read

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
Scalar retraction of chamber data without an algebraicity hypothesis on the interval
integrals or the corner primitives.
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

variable (μ : Integral k J) {L : Type*} [Field L] [Algebra k L] (ξ : Payload k B 3 →ₗ[k] L)
  (positive : Set B) (θ : L →ₗ[k] k)

theorem retract (k L : Type*) [Field k] [Field L] [Algebra k L] :
    ∃ f : L →ₗ[k] k, ∀ x, f (algebraMap k L x) = x := by
  have h : LinearMap.ker (Algebra.linearMap k L) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (algebraMap k L).injective
  obtain ⟨f,hf⟩ := (Algebra.linearMap k L).exists_leftInverse_of_injective h
  exact ⟨f,fun x => LinearMap.congr_fun hf x⟩

def cornersL (w : Payload k B 4) : Prop :=
  ∃ x y z t u : L, ξ (face k B 3 0 w) = t-z ∧ ξ (face k B 3 1 w) = u-x ∧
    ξ (face k B 3 2 w) = z-y ∧ ξ (face k B 3 3 w) = t-u ∧ ξ (lastFace k B 3 w) = y-x

def elementary (e a b c : B) := ξ (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c)))

structure ReadingL : Prop where
  full : Submodule.span k (insert (1:B) positive) = ⊤
  haar : ξ.comp (tensorAct τ 3 μ.e) = ξ
  units : ∀ a b c : B, elementary ξ 1 a b c = 0 ∧ elementary ξ a 1 b c = 0 ∧
      elementary ξ a b 1 c = 0 ∧ elementary ξ a b c 1 = 0
  reversal : ∀ x, x ∈ invSpace (tensorAct τ 3) → ξ x = -ξ (peel k B 2 x)
  trivial : ∀ e a b c : B, e ∈ invSpace τ → a ∈ invSpace τ → b ∈ invSpace τ → c ∈ invSpace τ →
    elementary ξ e a b c = 0
  corners : ∀ e a b c d : B, e ∈ positive → a ∈ positive → b ∈ positive →
    c ∈ positive → d ∈ positive →
      cornersL ξ (tensorAct τ 4 μ.e (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)))))

theorem corners_retract (w : Payload k B 4) (h : cornersL ξ w) :
    CornerValues (θ.comp ξ) w := by
  obtain ⟨x,y,z,t,u,h₁,h₂,h₃,h₄,h₅⟩ := h
  refine ⟨θ x,θ y,θ z,θ t,θ u,?_⟩
  simp only [LinearMap.comp_apply,h₁,h₂,h₃,h₄,h₅,map_sub,and_self]

theorem ReadingL.lower (h : ReadingL τ μ ξ positive) :
    Reading τ μ (θ.comp ξ) positive where
  full := h.full
  haar := by rw [LinearMap.comp_assoc,h.haar]
  units := by
    intro a b c
    obtain ⟨he,ha,hb,hc⟩ := h.units a b c
    change θ (elementary ξ 1 a b c) = 0 ∧ θ (elementary ξ a 1 b c) = 0 ∧
      θ (elementary ξ a b 1 c) = 0 ∧ θ (elementary ξ a b c 1) = 0
    simp only [he,ha,hb,hc,map_zero,and_self]
  reversal := by
    intro x hx
    simp only [LinearMap.comp_apply,h.reversal x hx,map_neg]
  trivial := by
    intro e a b c he ha hb hc
    change θ (elementary ξ e a b c) = 0
    rw [h.trivial e a b c he ha hb hc,map_zero]
  corners := fun _ _ _ _ _ he ha hb hc hd => corners_retract ξ θ _
    (h.corners _ _ _ _ _ he ha hb hc hd)

end LeanK6.PeriodMaps.Unpack

