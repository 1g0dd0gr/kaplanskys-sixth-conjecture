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

public import LeanK6.SphereIntegrality.Arithmetic.Simultaneous
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Data.Complex.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! An integral form of the representation over the ring of integers
of a number field gives an invariant finitely generated ℤ-module spanning
the complex fiber. The construction does not require projectivity. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems
open Module
set_option maxHeartbeats 530000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
variable {Γ : Type*} [Group Γ]

open scoped TensorProduct NumberField
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (τ : Γ →* Module.End ℂ V)

def IntegerForm : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NumberField F) (ι : F →+* ℂ),
    letI : Algebra (𝓞 F) ℂ := (ι.comp (algebraMap (𝓞 F) F)).toAlgebra
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module (𝓞 F) M) (_ : Module.Finite (𝓞 F) M)
      (σ : Γ →* Module.End (𝓞 F) M) (e : (ℂ ⊗[𝓞 F] M) ≃ₗ[ℂ] V),
      ∀ g x, τ g (e (1 ⊗ₜ[𝓞 F] x)) = e (1 ⊗ₜ[𝓞 F] σ g x)

theorem IntegerForm.lattice (h : IntegerForm τ) :
    ∃ S : Submodule ℤ V, S.FG ∧ Submodule.span ℂ (S : Set V) = ⊤ ∧
       ∀ g, Set.BijOn (τ g) S S := by
  obtain ⟨F,f,n,ι,h⟩ := h
  letI : Algebra (𝓞 F) ℂ := (ι.comp (algebraMap (𝓞 F) F)).toAlgebra
  obtain ⟨M,a,m,fin,σ,e,h⟩ := h
  exact simultaneous τ σ e h

theorem IntegerForm.stable (h : IntegerForm τ) (g : Γ) : StableLattice (τ g) := by
  obtain ⟨S,hS,span,inv⟩ := h.lattice τ
  exact ⟨S,hS,span,inv g⟩

end LeanK6.PeriodMaps.Sphere.LocalSystems
