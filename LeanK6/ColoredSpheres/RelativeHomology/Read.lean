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
public import LeanK6.ColoredSpheres.RelativeHomology.Common

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Periods on all four-point charts belonging to one multidegree.
A single primitive suffices, although different choices of the affine
origin for different charts are allowed. -/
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

variable (R : Type v) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]
  (hR : ∀ r : R, algebraMap R B r ∈ invSpace τ)
  (D : Submodule k (Payload k B 3))
  (hh : ∀ z ∈ D, tens k B (differential k B 3) (pack k B 2 z) = 0 →
    Covered k B R (pack k B 2 z))

/-- End loops use opposite complementary multiplications on invariants. -/
structure Along (D : Submodule k (Payload k B 3)) (ξ : Dual k (Payload k B 3)) : Prop where
  supported : ∀ x, a x ∈ D
  fixed : ∀ x, a x ∈ invSpace (tensorAct τ 3)
  turns : ∀ b x, a (ρ (γ b) x) = actAt τ T b (a x)
  origins : EndsAt w γ a ξ

include σ hs hm ht hw hR hh in
theorem Reading.pins {ι : Type*} {ξ : Dual k (Payload k B 3)} {positive : Set B}
    (h : Reading τ μ ξ positive) (g : ι → Bool → G)
    (f : ι → X →ₗ[k] Payload k B 3)
    (hf : ∀ i, Along τ T w ρ (g i) (f i) D ξ) :
    ∀ i, ∃ z, ∀ b, w.act (g i b) z = z := by
  obtain ⟨φ,_,hφ⟩ := h.primitive τ μ hs hm R hR D hh
  intro i
  have hfix (x : X) : tensorAct τ 3 μ.e (f i x) = f i x := by
    rw [(hf i).fixed x μ.e, μ.eps, one_smul]
  apply common_point τ σ T hs hm ht μ w ρ (g i) (f i) hw (hf i).fixed
    (hf i).turns ξ φ _ (hf i).origins
  intro x
  apply hφ
  rw [hfix]
  exact (hf i).supported x

end LeanK6.PeriodMaps.Unpack

