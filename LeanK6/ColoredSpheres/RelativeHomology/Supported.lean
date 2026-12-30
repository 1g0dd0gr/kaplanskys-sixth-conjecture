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

public import LeanK6.ColoredSpheres.RelativeHomology.AveragingCompatibility
public import LeanK6.Rigidity.PeriodMaps.DiskDescent

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Finite-degree information suffices for an invariant functional on
all two-chains. No assumption on unsupported Hochschild cycles, or
on finite-dimensionality of B, is used. -/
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

section
variable {A D : Type*} [AddCommGroup A] [AddCommGroup D] [Module k A] [Module k D]

theorem supported_functional (f : A →ₗ[k] D) (W : Submodule k A)
    (ξ : Dual k A) (h : W ⊓ ker f ≤ ker ξ) :
    ∃ φ : Dual k D, ∀ x ∈ W, φ (f x) = ξ x := by
  let g := f.comp W.subtype
  have hx : ξ.comp W.subtype ∈ range g.dualMap := by
    rw [range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun x hx => mem_ker.mp (h (show x.val ∈ W ⊓ ker f from ⟨x.property,hx⟩))
  obtain ⟨ψ,hψ⟩ := hx
  exact ⟨ψ,fun x hx => LinearMap.congr_fun hψ ⟨x,hx⟩⟩

theorem supported_average (f : A →ₗ[k] D) (W : Submodule k A)
    (ξ : Dual k A) (h : W ⊓ ker f ≤ ker ξ)
    (P : Module.End k D) (R : Module.End k A)
    (idem : P.comp P = P)
    (commute : P.comp f = f.comp R) (hi : ξ.comp R = ξ) :
    ∃ φ : Dual k D, φ.comp P = φ ∧ ∀ x, R x ∈ W → φ (f x) = ξ x := by
  obtain ⟨ψ,hψ⟩ := supported_functional f W ξ h
  refine ⟨ψ.comp P,by rw [comp_assoc, idem],fun x hx => ?_⟩
  rw [comp_apply,show P (f x) = f (R x) from LinearMap.congr_fun commute x,hψ _ hx]
  exact LinearMap.congr_fun hi x
end

variable (E : Integral k J) [FiniteDimensional k J] [CharZero k]
variable (hs : Function.Involutive (antipode k (A:=J))) (hm : MultActionCompat τ)

include hs hm in
theorem period_coboundary (R : Type v) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]
    (hR : ∀ r : R, algebraMap R B r ∈ invSpace τ)
    (D : Submodule k (Payload k B 3))
    (hh : ∀ z ∈ D, tens k B (differential k B 3) (pack k B 2 z) = 0 →
      Covered k B R (pack k B 2 z))
    (ξ : Dual k (Payload k B 3)) (hξ : ξ.comp (tensorAct τ 3 E.e) = ξ)
    (hi : ∀ e a b c : B, e ∈ invSpace τ → a ∈ invSpace τ → b ∈ invSpace τ → c ∈ invSpace τ →
      ξ (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c))) = 0)
    (closed : range (b₄ k B) ≤ ker ξ) :
    ∃ φ : Dual k (Payload k B 2), φ.comp (tensorAct τ 2 E.e) = φ ∧
      ∀ x, tensorAct τ 3 E.e x ∈ D → φ (b₃ k B x) = ξ x := by
  have h := (controls k B R D hh).trans (sup_le (central_killed τ E R hR ξ hξ hi) closed)
  exact supported_average _ D ξ h _ _ (average_idem E _) (average₃ τ E hs hm) hξ

end LeanK6.PeriodMaps.Unpack

