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

public import LeanK6.SphereIntegrality.Arithmetic.TriangularAction

@[expose] public section

/-!
# Continuity and boundedness of the ordinary matrix factors
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
open Module Prof
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 6100
set_option synthInstance.maxHeartbeats 42000

variable {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V]
    {p : ℕ} [Fact p.Prime] (σ : ℂ ≃+* PadicAlgCl p)
    (τ : Γ →* End ℂ V) (b : Γ → End ℂ V) (db : Differential τ b)

variable [FiniteDimensional ℂ V] (ρ : Completion Γ →* End ℂ V) (c : Lisse σ ρ)
    (eq : ρ.comp (iota Γ) = τ)

include c in
theorem sandwich_continuous (A : End ℂ V) (x : V) (f : Dual ℂ V) :
    Continuous fun z : Completion Γ × Completion Γ => σ (f (ρ z.1 (A (ρ z.2 x)))) := by
  let e := finBasis ℂ V
  have h : (fun z : Completion Γ × Completion Γ => σ (f (ρ z.1 (A (ρ z.2 x))))) =
      (fun z => ∑ i, σ (e.repr (ρ z.2 x) i) * σ (f (ρ z.1 (A (e i))))) := by
    funext z
    conv => lhs; rw [← e.sum_repr (ρ z.2 x)]
    simp only [map_sum, map_smul, smul_eq_mul, map_mul]
  rw [h]
  exact continuous_finsetSum _ (fun i _ =>
    ((c x (e.coord i)).comp continuous_snd).mul ((c (A (e i)) f).comp continuous_fst))

include c eq in
theorem ordinary_bound (x : V) (f : Dual ℂ V) :
    ∃ B : ℝ, ∀ g : Γ, ‖σ (f (τ g x))‖ ≤ B := by
  obtain ⟨B, h⟩ := isCompact_univ.bddAbove_image (c x f).norm.continuousOn
  exact ⟨B, fun g => by rw [← eq]; exact h (Set.mem_image_of_mem _ (Set.mem_univ (iota Γ g)))⟩

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
