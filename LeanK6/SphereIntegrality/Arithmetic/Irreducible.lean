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

public import LeanK6.Rigidity.PeriodMaps.Constituent
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Irreducibility of the action on a simple constituent. -/
noncomputable section
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000
open Module
namespace LeanK6.PeriodMaps.Constituent.Extension
variable {K V W Γ : Type*} [Field K] [Group Γ] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def Irreducible (τ : Γ →* Module.End K V) : Prop :=
  ∀ U : Submodule K V, Stable τ U → U ≠ ⊥ → U = ⊤

theorem Simple.act_irred {τ : Γ →* Module.End K V} (a : Simple τ) : Irreducible a.act := by
  intro U hU hn
  let P := U.map a.W.subtype
  have hp : P ≠ ⊥ := by
    intro e
    apply hn
    exact (Submodule.map_injective_of_injective a.W.subtype_injective) (e.trans (Submodule.map_bot _).symm)
  have stable : Stable τ P := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨a.act g x,hU g x hx,rfl⟩
  have eq : P = a.W := a.minimal P (by rintro _ ⟨x,_,rfl⟩; exact x.property) hp stable
  apply Submodule.map_injective_of_injective a.W.subtype_injective
  rwa [Submodule.map_top,Submodule.range_subtype]

theorem equivariant_bijective {τ : Γ →* Module.End K V} {ρ : Γ →* Module.End K W}
    (hτ : Irreducible τ) (hρ : Irreducible ρ) (f : V →ₗ[K] W) (hn : f ≠ 0)
    (he : ∀ g x, f (τ g x) = ρ g (f x)) : Function.Bijective f := by
  have a : Stable τ (LinearMap.ker f) := by
    intro g x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [he,hx,map_zero]
  have b : Stable ρ (LinearMap.range f) := by
    rintro g _ ⟨x,rfl⟩
    exact ⟨τ g x,he g x⟩
  refine ⟨LinearMap.ker_eq_bot.mp ?_,LinearMap.range_eq_top.mp ?_⟩
  · by_contra h
    exact hn (LinearMap.ker_eq_top.mp (hτ _ a h))
  · exact hρ _ b (mt LinearMap.range_eq_bot.mp hn)

theorem schur_scalar [IsAlgClosed K] [FiniteDimensional K V] [Nontrivial V]
    {τ : Γ →* Module.End K V} (hτ : Irreducible τ) (T : Module.End K V)
    (he : ∀ g x, T (τ g x) = τ g (T x)) : ∃ a : K, T = a • 1 := by
  obtain ⟨eig,heig⟩ := T.exists_eigenvalue
  let F : Module.End K V := T - eig • 1
  refine ⟨eig,sub_eq_zero.mp ?_⟩
  change F = 0
  apply LinearMap.ker_eq_top.mp
  apply hτ
  · intro g x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have e : F (τ g x) = τ g (F x) := by
      simp [F,he,map_sub]
    rw [e,hx,map_zero]
  · obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heig
    intro ez
    apply hne
    have m : x ∈ LinearMap.ker F := by
      rw [LinearMap.mem_ker]
      change T x - eig • x = 0
      exact sub_eq_zero.mpr (Module.End.HasEigenvector.apply_eq_smul ⟨hx,hne⟩)
    simpa [ez] using m


end LeanK6.PeriodMaps.Constituent.Extension

namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
theorem dual_vector (v : V) (n : v ≠ 0) : ∃ f : Dual K V, f v = 1 := by
  obtain ⟨f,hf,_⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (show v ∉ (⊥ : Submodule K V) from n) inferInstance
  exact ⟨(f v)⁻¹ • f,by rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hf]⟩


end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
