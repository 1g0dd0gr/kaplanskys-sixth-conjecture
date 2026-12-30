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

public import LeanK6.ColoredSpheres.RibbonOperators.MaxTail

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Tail simplicity in the quotient by a maximal equivariant ideal -/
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

variable {F : Type*} [Ring F] [Algebra k F] {σ : J →ₐ[k] Module.End k F}
  {τ : F →ₐ[k] F} (q : A →ₐ[k] F) (hq : Function.Surjective q)
  (he : Equivariant ρ σ q.toLinearMap) (hd : ∀ x, q (δ x) = τ (q x))

include hq he hd in
theorem generated_map (G : Generated ρ δ W) : Generated σ τ (W.map q.toLinearMap) := by
  refine ⟨G.fg.map _, ?_, ?_, ?_, ?_, Channel.induced_mul _ _ q hq he G.compat,
    Channel.induced_unit _ _ q he G.unit⟩
  · rintro g _ ⟨x,hx,rfl⟩
    exact ⟨ρ g x,G.stable g x hx,he g x⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [AlgHom.toLinearMap_apply,← hd,G.degree x hx,map_smul]
  · simp_rw [← Submodule.map_pow,← Submodule.map_iSup,G.total,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr hq
  · intro g y
    obtain ⟨x,rfl⟩ := hq y
    have E (z : A) : q (ρ g z) = σ g (q z) := he g z
    rw [← E,← hd,← hd,G.commute,E]

include he hd in
theorem good_comap {Y : Submodule k F} (hy : Good σ τ Y) :
    Good ρ δ (Y.comap q.toLinearMap) := by
  constructor
  · intro g x hx
    rw [Submodule.mem_comap, he g x]
    exact hy.stable _ _ hx
  · intro x hx
    rw [Submodule.mem_comap,AlgHom.toLinearMap_apply,hd]
    exact hy.scale _ hx
  · intro x hx y
    rw [Submodule.mem_comap,AlgHom.toLinearMap_apply,map_mul]
    exact hy.right _ hx _

include hq he hd in
theorem simple_map (hU : MaximalAvoid ρ δ W U) (hk : ∀ x, q x = 0 ↔ x ∈ U) :
    SimpleTail σ τ (W.map q.toLinearMap) := by
  intro Y hY hn
  by_contra h
  have h0 : NoTail W (Y.comap q.toLinearMap) := by
    intro n h'
    apply h
    refine ⟨n,?_⟩
    rw [← Submodule.map_pow,Submodule.map_le_iff_le_comap]
    exact h'
  have h1 : U ≤ Y.comap q.toLinearMap := by
    intro x hx
    change q x ∈ Y
    rw [(hk x).mpr hx]; exact Y.zero_mem
  have h2 := hU.maximal _ (good_comap q he hd hY) h1 h0
  apply hn
  refine eq_bot_iff.mpr ?_
  intro y hy
  obtain ⟨x,rfl⟩ := hq y
  exact (hk x).mpr (h2 hy)

include hq in
theorem avoid_map (W : Submodule k A) (hn : NoTail W U) (hk : ∀ x, q x = 0 ↔ x ∈ U) :
    NoTail (W.map q.toLinearMap) ⊥ := by
  intro n h
  rw [← Submodule.map_pow,Submodule.map_le_iff_le_comap] at h
  exact hn n fun x hx => (hk x).mp (h hx)

end Tails
end LeanK6.ColoredSpheres.Braid


