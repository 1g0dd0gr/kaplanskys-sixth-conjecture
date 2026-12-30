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

public import LeanK6.ColoredSpheres.RelativeHomology.Fixed
public import LeanK6.Rigidity.PeriodMaps.Adjoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! The affine fixed point given by the Hochschild primitive (§4.4).
The calculation allows any simultaneous change of origin o for a given
pair of adjacent turns, and no triviality of the frame action is required. -/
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

variable (μ : Integral k J) [FiniteDimensional k J] [CharZero k] [∀ i, NeZero (d i)]
  {G X : Type*} [Group G] [AddCommGroup X] [Module k X]
  (w : Period k G (Dual k X)) (ρ : G →* Module.End k X) (γ : Bool → G)
  (a : X →ₗ[k] Payload k B 3)
  (hw : w.T = Adjoint.dualAction ρ)
  (hinv : ∀ x, a x ∈ invSpace (tensorAct τ 3))
  (hact : ∀ b x, a (ρ (γ b) x) = actAt τ T b (a x))

include σ hs hm ht μ hw hinv hact in
theorem bracket_pin (φ : Dual k (Payload k B 2)) (b : Bool) :
    w.T (γ b) (φ.comp ((bracket k B b).comp a)) =
      φ.comp ((bracket k B b).comp a) := by
  rw [hw]
  apply LinearMap.ext
  intro x
  change φ (bracket k B b (a (ρ ((γ b)⁻¹) x))) = φ (bracket k B b (a x))
  congr 1
  rw [← bracket_fixed τ σ T hs hm ht μ b _ (hinv (ρ ((γ b)⁻¹) x)), ← hact,
    ← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]

def EndsAt (ξ : Dual k (Payload k B 3)) : Prop :=
  ∃ o : Dual k X, w.b (γ false) = o - w.T (γ false) o ∧
    w.b (γ true) = (ξ.comp a + o) - w.T (γ true) (ξ.comp a + o)

include σ hs hm ht μ hw hinv hact in
theorem common_point (ξ : Dual k (Payload k B 3)) (φ : Dual k (Payload k B 2))
    (hp : ∀ x, φ (b₃ k B (a x)) = ξ (a x)) (he : EndsAt w γ a ξ) :
    ∃ z, ∀ b, w.act (γ b) z = z := by
  obtain ⟨o,h₀,h₁⟩ := he
  let P : Bool → Dual k X := fun b => φ.comp ((bracket k B b).comp a)
  have fixed (b : Bool) : w.T (γ b) (P b) = P b :=
    bracket_pin τ σ T hs hm ht μ w ρ γ a hw hinv hact φ b
  have hξ : ξ.comp a = P true - P false := by
    apply LinearMap.ext
    intro x
    change ξ (a x) = φ (terminal k B (a x)) - φ (initial k B (a x))
    rw [← hp,difference,LinearMap.sub_apply,map_sub]
  refine ⟨o - P false, ?_⟩
  intro b
  cases b with
  | false =>
    rw [Period.act,h₀,map_sub,fixed]
    abel
  | true =>
    rw [Period.act,h₁,hξ,map_sub,map_add,map_sub,fixed]
    abel

end LeanK6.PeriodMaps.Unpack

