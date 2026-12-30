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

public import LeanK6.Rigidity.PeriodMaps.Rigidity
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! An integral structure in the sense of scalar extension from a
finite-type module over a number ring gives one stable lattice for the
whole monodromy group. Neither freeness nor a globally chosen integral
basis of the module is necessary. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems
open Module
set_option maxHeartbeats 530000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
variable {Γ : Type*} [Group Γ]

open scoped TensorProduct
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {R M : Type*} [CommRing R] [Algebra R K]
  [AddCommGroup M] [Module R M]
  (τ : Γ →* Module.End K V) (σ : Γ →* Module.End R M)
  (e : (K ⊗[R] M) ≃ₗ[K] V)

def inclusion : M →ₗ[ℤ] V :=
  (e.toLinearMap.restrictScalars ℤ).comp ((TensorProduct.mk R K M 1).restrictScalars ℤ)

theorem inclusion_spans :
    Submodule.span K (LinearMap.range (inclusion e) : Set V) = ⊤ := by
  let S := Submodule.span K (LinearMap.range (inclusion e) : Set V)
  refine top_unique ?_
  intro v hv
  clear hv
  obtain ⟨z,rfl⟩ := e.surjective v
  change e z ∈ S
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact S.zero_mem
  | tmul a x =>
    have hx : e (1 ⊗ₜ[R] x) ∈ S := Submodule.subset_span (show e (1 ⊗ₜ[R] x) ∈
      (LinearMap.range (inclusion e) : Set V) from ⟨x,rfl⟩)
    have h := S.smul_mem a hx
    rwa [← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one] at h
  | add _ _ ha hb => rw [map_add]; exact S.add_mem ha hb

theorem simultaneous [Module.Finite ℤ R] [Module.Finite R M]
    (eqv : ∀ g x, τ g (e (1 ⊗ₜ[R] x)) = e (1 ⊗ₜ[R] σ g x)) :
    ∃ S : Submodule ℤ V, S.FG ∧ Submodule.span K (S : Set V) = ⊤ ∧
       ∀ g, Set.BijOn (τ g) S S := by
  letI : Module.Finite ℤ M := Module.Finite.trans R M
  let S := LinearMap.range (inclusion e)
  refine ⟨S,?_,inclusion_spans e,?_⟩
  · rw [show S = Submodule.map (inclusion e) ⊤ from (Submodule.map_top _).symm]
    exact Submodule.FG.map _ Module.Finite.fg_top
  have stable (g : Γ) : Set.MapsTo (τ g) S S := by
    rintro _ ⟨x,rfl⟩
    exact ⟨σ g x,(eqv g x).symm⟩
  have inv (g : Γ) (v : V) : τ g (τ g⁻¹ v) = v := by
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
  intro g
  have cancel : Function.LeftInverse (τ g⁻¹) (τ g) := fun v => by
    simpa using inv g⁻¹ v
  exact ⟨stable g,cancel.injective.injOn,fun v hv => ⟨τ g⁻¹ v,stable g⁻¹ hv,inv g v⟩⟩

end LeanK6.PeriodMaps.Sphere.LocalSystems
