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

public import LeanK6.ColoredSpheres.RelativeHomology.Terminal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
Inertia on each Hochschild bracket. Complementary twists agree on the invariant
subspace.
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

variable (E : Integral k J) [FiniteDimensional k J] [CharZero k] [∀ i, NeZero (d i)]

include E hs in
theorem unrotate_inv (z : Payload k B 3) (hz : peel k B 2 z ∈ invSpace (tensorAct τ 3)) :
    z ∈ invSpace (tensorAct τ 3) := by
  have h : tensorAct τ 3 E.e z = z := by
    apply (peel k B 2).injective
    erw [peel_average τ E hs 2 z,hz E.e,E.eps,one_smul]
  exact h ▸ average_mem E (tensorAct τ 3) z

include E σ hs hm ht in
theorem initial_fixed (x : Payload k B 3) (hx : x ∈ invSpace (tensorAct τ 3)) :
    initial k B (second4 τ T x) = initial k B x := by
  obtain ⟨z,rfl⟩ := (peel k B 2).surjective x
  have h := unrotate_inv τ hs E z hx
  rw [second_rot,initial_rot,initial_rot,terminal_fixed τ σ T hs hm ht _ h]

include E σ hs hm ht in
theorem bracket_fixed (edge : Bool) (x : Payload k B 3) (hx : x ∈ invSpace (tensorAct τ 3)) :
    bracket k B edge (actAt τ T edge x) = bracket k B edge x := by
  cases edge with
  | false => exact initial_fixed τ σ T hs hm ht E x hx
  | true => exact terminal_fixed τ σ T hs hm ht x hx

end LeanK6.PeriodMaps.Unpack

