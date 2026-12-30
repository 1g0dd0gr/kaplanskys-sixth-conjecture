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

public import LeanK6.ColoredSpheres.Cabling.Harmonic
public import LeanK6.Rigidity.PeriodMaps.Adjoint
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

set_option autoImplicit false

/-! Parts and duals of semisimple representations. -/
noncomputable section
namespace LeanK6.PeriodMaps.Harmonic

variable {K G E D : Type*} [Field K] [Group G] [AddCommGroup E] [Module K E]
  [AddCommGroup D] [Module K D]

/-- A stable part of a semisimple representation is semisimple. -/
theorem Semisimple.part {ρ : G →* Module.End K E} {σ : G →* Module.End K D} (h : Semisimple ρ)
    (j : D →ₗ[K] E) (hj : Function.Injective j) (e : ∀ g x, j (σ g x) = ρ g (j x)) :
    Semisimple σ := by
  intro W hW
  obtain ⟨U,c,hU⟩ := h (W.map j) (by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨σ g x,hW g x hx,e g x⟩)
  refine ⟨U.comap j,⟨?_,?_⟩,fun g x hx => ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hu
    apply hj
    rw [map_zero]
    exact (Submodule.disjoint_def.mp c.disjoint) (j x) ⟨x,hx,rfl⟩ hu
  · rw [codisjoint_iff,eq_top_iff]
    intro x _
    obtain ⟨_,⟨w,hw,rfl⟩,u,hu,q⟩ := Submodule.mem_sup.mp
      (show j x ∈ W.map j ⊔ U by rw [c.codisjoint.eq_top]; trivial)
    refine Submodule.mem_sup.mpr ⟨w,hw,x-w,?_,add_sub_cancel w x⟩
    change j (x-w) ∈ U
    rw [map_sub,← q,add_sub_cancel_left]
    exact hu
  · change j (σ g x) ∈ U
    rw [e]
    exact hU g _ hx

/-- The dual of a finite-dimensional semisimple representation is semisimple. -/
theorem Semisimple.dual [FiniteDimensional K E] {ρ : G →* Module.End K E} (h : Semisimple ρ) :
    Semisimple (Adjoint.dualAction ρ) := by
  intro W hW
  obtain ⟨U,c,hU⟩ := h W.dualCoannihilator (fun g x hx => by
    rw [Submodule.mem_dualCoannihilator] at hx ⊢
    intro φ hφ
    have := hx _ (hW g⁻¹ φ hφ)
    change φ (ρ (g⁻¹)⁻¹ x) = 0 at this
    rwa [inv_inv] at this)
  refine ⟨U.dualAnnihilator,?_,fun g φ hφ => ?_⟩
  · have := Subspace.isCompl_dualAnnihilator c
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq] at this
  · rw [Submodule.mem_dualAnnihilator] at hφ ⊢
    intro x hx
    exact hφ _ (hU g⁻¹ x hx)
end LeanK6.PeriodMaps.Harmonic
end
