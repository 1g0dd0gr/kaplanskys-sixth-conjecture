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

public import LeanK6.ColoredSpheres.RelativeHomology.Windows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
The first two-slot turn fixes both summands after the merger of opposite sides. The
complementary identity holds on invariant inputs.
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
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid
variable {n : ℕ} {d : Fin n → ℕ} (σ : J ≃ₐ[k] SplitAlg k d)
variable (T : LeanK6.ColoredSpheres.Braid.Crossing k J)
  (hs : Function.Involutive (antipode k (A:=J))) (hm : MultActionCompat τ)
  (ht : τ T.curl = 1)
local notation "S" => antipode k (A:=J)

local notation "Z" => B ⊗[k] B
local notation "α" => TensorProduct.assoc k B B (B ⊗[k] B)

include hs hm ht in
theorem first_slot (x : Payload k B 3) :
    face k B 2 0 (first4 τ T x) = face k B 2 0 x := by
  change B ⊗[k] (B ⊗[k] (B ⊗[k] B)) at x
  obtain ⟨z,rfl⟩ := (α).surjective x
  change merge k B Z (turnFirst τ T Z (α z)) = merge k B Z (α z)
  rw [turnFirst_join]
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a b =>
    simp only [merge,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply,LinearMap.rTensor_tmul,product_turn τ T hs hm ht]

theorem last_pair (u v : Z) :
    face k B 2 2 (α (u ⊗ₜ[k] v)) =
      TensorProduct.assoc k B B B (u ⊗ₜ[k] LinearMap.mul' k B v) := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,TensorProduct.add_tmul,hx,hy]
  | tmul a b =>
    rw [TensorProduct.assoc_tmul,TensorProduct.assoc_tmul]
    change ((LinearMap.mul' k B).lTensor B).lTensor B (a ⊗ₜ[k] (b ⊗ₜ[k] v)) = _
    rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul]

include hs hm ht in
theorem last_slot (z : Z ⊗[k] Z) :
    face k B 2 2 (α ((T.fullTurn τ τ).toLinearMap.lTensor Z z)) = face k B 2 2 (α z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a b =>
    rw [LinearMap.lTensor_tmul,last_pair,last_pair,LinearEquiv.coe_coe,product_turn τ T hs hm ht]

variable [CharZero k] [∀ i, NeZero (d i)]

include σ hs hm ht in
theorem complement_slot (x : Payload k B 3) (hx : x ∈ invSpace (tensorAct τ 3)) :
    face k B 2 2 (first4 τ T x) = face k B 2 2 x := by
  change B ⊗[k] (B ⊗[k] (B ⊗[k] B)) at x
  obtain ⟨z,rfl⟩ := (α).surjective x
  have hz : z ∈ invSpace (pair (pair τ τ) (pair τ τ)) := by
    intro g
    apply (α).injective
    exact (reassoc τ τ (pair τ τ) g z).trans ((hx g).trans (map_smul α _ _).symm)
  change face k B 2 2 (turnFirst τ T Z (α z)) = _
  rw [turnFirst_join,pair_complement τ σ T hs ht z hz]
  exact last_slot τ T hs hm ht z

include σ hs hm ht in
theorem terminal_fixed (x : Payload k B 3) (hx : x ∈ invSpace (tensorAct τ 3)) :
    terminal k B (first4 τ T x) = terminal k B x := by
  rw [terminal,LinearMap.add_apply,LinearMap.add_apply]
  exact congrArg₂ (· + ·) (first_slot τ T hs hm ht x) (complement_slot τ σ T hs hm ht x hx)

end LeanK6.PeriodMaps.Unpack

