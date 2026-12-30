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

public import LeanK6.SphereIntegrality.Arithmetic.TriangularContinuous

@[expose] public section

/-!
# A uniform bound for a differentiated generator between two compact factors
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
open Module Prof
open scoped Classical
set_option maxHeartbeats 190000
set_option synthInstance.maxSize 6100
set_option synthInstance.maxHeartbeats 42000

variable {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V]
    {p : ℕ} [Fact p.Prime] (σ : ℂ ≃+* PadicAlgCl p)
    (τ : Γ →* End ℂ V) (b : Γ → End ℂ V) (db : Differential τ b)

variable [FiniteDimensional ℂ V] (ρ : Completion Γ →* End ℂ V) (c : Lisse σ ρ)
    (eq : ρ.comp (iota Γ) = τ)

theorem compact_pair_bound {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (d : X × X → ℝ) (hd : Continuous d) : ∃ B, ∀ x y, d (x,y) ≤ B := by
  obtain ⟨B,hB⟩ := isCompact_univ.bddAbove_image hd.continuousOn
  exact ⟨B,fun x y => hB (Set.mem_image_of_mem d (Set.mem_univ (x,y)))⟩

include c eq in
theorem one_generator (A : End ℂ V) (x : V) (f : Dual ℂ V) :
    ∃ B : ℝ, ∀ u v : Γ, ‖σ (f (τ u (A (τ v x))))‖ ≤ B := by
  let d (t : Completion Γ × Completion Γ) := ‖σ (f (ρ t.1 (A (ρ t.2 x))))‖
  have hd : Continuous d := (sandwich_continuous σ ρ c A x f).norm
  obtain ⟨B,hB⟩ := compact_pair_bound d hd
  refine ⟨B,fun u v => ?_⟩
  have e (g : Γ) : τ g = ρ (iota Γ g) := (DFunLike.congr_fun eq g).symm
  rw [e u,e v]
  exact hB (iota Γ u) (iota Γ v)

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
