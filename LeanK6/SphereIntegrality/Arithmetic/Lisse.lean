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

public import LeanK6.SphereIntegrality.Arithmetic.Finite
public import LeanK6.SphereIntegrality.Arithmetic.PowerTraces
public import LeanK6.SphereIntegrality.Arithmetic.Character
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Pullback of continuous lisse representations to a dense discrete group, using the
topology at the target finite place.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Constituent
variable {Δ Γ V : Type*} [Group Γ] [Group Δ] [TopologicalSpace Δ]
    [AddCommGroup V] [Module ℂ V] {p : ℕ} [Fact p.Prime]
    (σ : ℂ ≃+* PadicAlgCl p) (ρ : Δ →* End ℂ V)

def Lisse : Prop :=
  ∀ (x : V) (ℓ : V →ₗ[ℂ] ℂ), Continuous fun g => σ (ℓ (ρ g x))

variable (δ : Γ →* Δ) (h : Lisse σ ρ)
include h

theorem dense_stable (W : Submodule ℂ V) (hw : Stable (ρ.comp δ) W)
    (g : Δ) (hg : g ∈ closure (Set.range δ)) (x : V) (hx : x ∈ W) :
    ρ g x ∈ W := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
  intro ℓ hℓ
  have c := isClosed_eq (h x ℓ) (continuous_const (y := (0 : PadicAlgCl p)))
  have zero : Set.range δ ⊆ {g : Δ | σ (ℓ (ρ g x)) = 0} := by
    rintro _ ⟨a,rfl⟩
    exact ((map_eq_zero_iff _ σ.injective).mpr
      ((W.mem_dualAnnihilator ℓ).mp hℓ _ (hw a x hx)))
  exact (map_eq_zero_iff _ σ.injective).mp (closure_minimal zero c hg)

theorem dense_semi (G : Subgroup Δ) (i : ∀ a, δ a ∈ G)
    (dense : (G : Set Δ) ⊆ closure (Set.range δ))
    (s : (ordinary (ρ.comp G.subtype)).SplitAction) :
    (ordinary (ρ.comp δ)).SplitAction := by
  intro W hw
  obtain ⟨U,hU,hu⟩ := s W (fun g => dense_stable σ ρ δ h W hw g.val (dense g.property))
  exact ⟨U,hU,fun a => hu ⟨δ a,i a⟩⟩

theorem continuous_trace [FiniteDimensional ℂ V] :
    Continuous (fun g => σ (character ρ g)) := by
  let b := Module.finBasis ℂ V
  have hc : Continuous (fun g => ∑ i, σ ((b.coord i) (ρ g (b i)))) :=
    continuous_finsetSum (f:=fun i g => σ ((b.coord i) (ρ g (b i)))) Finset.univ (fun i _ => h (b i) (b.coord i))
  convert hc using 1
  funext g
  rw [character,LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace,map_sum]
  simp only [Matrix.diag_apply,LinearMap.toMatrix_apply]; rfl

theorem compact_bound [FiniteDimensional ℂ V] [CompactSpace Δ] :
    ∃ b : ℝ, ∀ g, ‖σ (character ρ g)‖ ≤ b := by
  obtain ⟨b,hb⟩ := isCompact_univ.bddAbove_image (continuous_trace σ ρ h).norm.continuousOn
  exact ⟨b,fun g => hb ⟨g,Set.mem_univ _,rfl⟩⟩

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
