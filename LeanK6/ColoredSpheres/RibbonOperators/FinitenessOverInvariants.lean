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

public import LeanK6.ColoredSpheres.RibbonOperators.Low

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # A finitely generated braided algebra is finite over its invariants -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
namespace Tails
open LeanK6.PeriodMaps.InvariantIntegral
variable {A : Type*} [Ring A] [Algebra k A]

variable {ρ : J →ₐ[k] Module.End k A} {δ : A →ₐ[k] A} {W U V : Submodule k A}
variable {T : Crossing k J}

theorem from_slice (G : Generated ρ δ W) {n : ℕ} (h : W ^ n ≤ slice ρ W n)
    (R : Type*) [CommRing R] [Algebra k R] [Algebra R A] [IsScalarTower k R A]
    (hinj : Function.Injective (algebraMap R A))
    (hall : ∀ x ∈ RibbonOperators.invSpace ρ, ∃ r : R, algebraMap R A r = x) :
    Algebra.FiniteType k R ∧ Module.Finite R A := by
  obtain ⟨S,hS,H⟩ := low_subalgebra R hinj G.fg n
  haveI : Algebra.FiniteType k S := hS
  haveI : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  have hc (i : ℕ) (hi : i ≤ n) (x : A) (hx : x ∈ piece ρ W i) :
      ∃ r : S, algebraMap S A r = x := by
    obtain ⟨r,rfl⟩ := hall x hx.2
    exact ⟨⟨r,H r (below_le hi hx.1)⟩,rfl⟩
  haveI : Module.Finite S A := finite_from_low G h S hc
  haveI : Module.Finite S R := Module.Finite.of_injective
    (IsScalarTower.toAlgHom S R A).toLinearMap hinj
  exact ⟨Algebra.FiniteType.trans hS (inferInstance : Algebra.FiniteType S R),
    Module.Finite.of_restrictScalars_finite S R A⟩

theorem finite [IsSemisimpleRing J] [Module.Finite k J] [CharZero k] [IsAlgClosed k]
    (G : Generated ρ δ W) (hb : Channel.Braided ρ T)
    (hs : Function.Involutive (antipode k (A:=J)))
    (R : Type*) [CommRing R] [Algebra k R] [Algebra R A] [IsScalarTower k R A]
    (hinj : Function.Injective (algebraMap R A))
    (hall : ∀ x ∈ RibbonOperators.invSpace ρ, ∃ r : R, algebraMap R A r = x) :
    Algebra.FiniteType k R ∧ Module.Finite R A := by
  obtain ⟨n,h⟩ := generated_slice G hb hs
  exact from_slice G h R hinj hall

end Tails
end LeanK6.ColoredSpheres.Braid
