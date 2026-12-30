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

public import LeanK6.SphereIntegrality.IntegralModels.Steps
public import LeanK6.SphereIntegrality.NormDeformations.Represent
public import LeanK6.SphereIntegrality.IntegralModels.Harmonic

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Matrix Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5700
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LeanK6.PeriodMaps Harmonic Spheres

namespace Tilt
variable {Γ X K : Type} [Group Γ] [MulAction Γ X] [TopologicalSpace X]
    [PreconnectedSpace X] [ContinuousConstSMul Γ X]
    [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}
    {θ : ℕ → ℝ} {p : X → Fin n → ℝ} {B : X → IsoMat n K}

def change (B : X → IsoMat n K) (x y : X) (U : Sq n (Coeff K)) :=
  embed K n (B x).val * U * embed K n ((B y)⁻¹).val

omit [TopologicalSpace X] [PreconnectedSpace X] in
theorem change_mul (x y z : X) (U V : Sq n (Coeff K)) :
    change B x y U * change B y z V = change B x z (U * V) := by
  have e : embed K n ((B y)⁻¹).val * embed K n (B y).val = 1 := by
    rw [← map_mul,Units.inv_mul,map_one]
  unfold change
  simp only [← mul_assoc]
  rw [mul_assoc _ (embed K n ((B y)⁻¹).val) _,e,mul_one]

def Link (θ : ℕ → ℝ) (p : X → Fin n → ℝ) (B : X → IsoMat n K)
    (x y : X) (U : IsoMat n (Coeff K)) : Prop :=
  eval U.val = 1 ∧ Control θ (p x) (p y) (change B x y U.val)

omit [TopologicalSpace X] [PreconnectedSpace X] in
theorem Link.mul {x y z : X} {U V : IsoMat n (Coeff K)}
    (a : Link θ p B x y U) (b : Link θ p B y z V) : Link θ p B x z (U*V) := by
  refine ⟨by rw [Units.val_mul,map_mul,a.1,b.1,one_mul],?_⟩
  rw [Units.val_mul,← change_mul (y := y)]
  exact a.2.mul b.2

def acting (A : Γ →* Sq n K) : Γ →* IsoMat n (Coeff K) :=
  ( (embed K n).toMonoidHom.comp A ).toHomUnits

theorem acting_eq (A : Γ →* Sq n K) (g : Γ) :
    (acting A g).val = embed K n (A g) := rfl

structure Transport (A : Γ →* Sq n K) (θ : ℕ → ℝ) (p : X → Fin n → ℝ)
    (B : X → IsoMat n K) where
  τ : Step X (IsoMat n (Coeff K))
  equiv : ∀ g x, ∀ᶠ y in 𝓝 x, τ.val (g • x) (g • y) * acting A g = acting A g * τ.val x y
  local_link : ∀ x, ∀ᶠ y in 𝓝 x, Link θ p B x y (τ.val x y) ∧ Link θ p B y x (τ.val x y)⁻¹

theorem transport_tilts {S N : Type} [TopologicalSpace S] [Group N] [MulAction N S]
    [SimplyConnectedSpace S] [LocallyPathConnectedSpace S] {π : S → X} (cov : Paving π N)
    (o : X) (A : Γ →* Sq n K) (T : Transport A θ p B)
    (ht : Tendsto θ atTop (𝓝 0))
    (bounds : ∀ g x, ∀ j k, ‖((B (g • x)).val * A g * ((B x)⁻¹).val) j k‖ ≤
      Real.exp (p x k - p (g • x) j)) : HasTilts A ∅ := by
  obtain ⟨f,hf,ho⟩ := flat_of_paving T.τ cov o
  have rel := all_of_flat T.τ hf (Link θ p B) (fun _ _ _ _ _ => Link.mul)
    T.local_link o ho
  obtain ⟨Y,hY⟩ := monodromy T.τ (fun g _ => acting A g) T.equiv hf o ho
    (fun g h _ => map_mul _ g h)
  apply hasTilts A ((Units.coeHom _).comp Y) _ ht (p o) (B o)
  · intro g
    change Control θ _ _ (change B o o (Y g).val)
    rw [hY,Units.val_mul,← change_mul (y := g • o)]
    apply (rel _).2.mul
    rw [acting_eq,change,← map_mul,← map_mul]
    exact Control.constant _ (bounds g o)
  · intro g
    change eval (Y g).val = A g
    rw [hY,Units.val_mul,map_mul,(rel _).1,one_mul,acting_eq,eval_embed]

end Tilt
end SphereIntegrality
end
