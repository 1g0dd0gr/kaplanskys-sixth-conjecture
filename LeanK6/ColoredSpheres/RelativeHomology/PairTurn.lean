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

public import LeanK6.ColoredSpheres.RelativeHomology.Closed
public import LeanK6.ColoredSpheres.RelativeHomology.Slide
public import LeanK6.ColoredSpheres.RibbonOperators.Pivot

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Balanced monodromy is transparent after multiplication and may be
moved to the complementary pair on invariant tensors. -/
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

include hs ht in
theorem twist_one : τ T.twist = 1 := by
  have h := congrArg τ (T.twist_curl hs)
  rw [map_mul,map_one,ht,mul_one] at h
  exact h

include hs ht in
theorem pair_turn :
    (T.fullTurn τ τ).toLinearMap = pair τ τ T.twist := by
  apply LinearMap.ext
  intro x
  rw [LinearEquiv.coe_coe,T.fullTurn_twist τ τ hs,ht,TensorProduct.map_one]
  rfl

include hs hm ht in
theorem product_turn (z : B ⊗[k] B) :
    LinearMap.mul' k B (T.fullTurn τ τ z) = LinearMap.mul' k B z := by
  have h := LinearMap.congr_fun (pair_turn τ T hs ht) z
  rw [LinearEquiv.coe_coe] at h
  rw [h,product_equiv τ hm,twist_one τ T hs ht]
  rfl

variable [CharZero k] [∀ i, NeZero (d i)]

include hs σ in
theorem twist_self : S T.twist = T.twist := by
  have hr := congrArg S (T.twist_curl hs)
  rw [antipode_product k,T.antipode_curl σ hs,antipode_one] at hr
  calc
    S T.twist = T.twist * (T.curl * S T.twist) := by rw [← mul_assoc,T.twist_curl hs,one_mul]
    _ = T.twist := by rw [hr,mul_one]

include hs ht σ in
theorem pair_complement (z : (B ⊗[k] B) ⊗[k] (B ⊗[k] B))
    (hz : z ∈ invSpace (pair (pair τ τ) (pair τ τ))) :
    (T.fullTurn τ τ).toLinearMap.rTensor (B ⊗[k] B) z =
      (T.fullTurn τ τ).toLinearMap.lTensor (B ⊗[k] B) z := by
  rw [pair_turn τ T hs ht]
  have h := slide (pair τ τ) (pair τ τ) T.twist z hz
  rw [twist_self σ T hs] at h
  exact h

end LeanK6.PeriodMaps.Unpack

