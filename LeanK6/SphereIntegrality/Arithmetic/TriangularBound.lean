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

public import LeanK6.SphereIntegrality.Arithmetic.TriangularProducts
public import LeanK6.SphereIntegrality.Arithmetic.TriangularTerm

@[expose] public section

/-!
# Uniform bounds for the differential of a representation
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

include c eq db in
theorem differential_bound [Monoid.FG Γ] (x : V) (f : Dual ℂ V) :
    ∃ B : ℝ, ∀ g : Γ, ‖σ (f (b g x))‖ ≤ B := by
  obtain ⟨a,gen,fin⟩ := Monoid.fg_iff.mp (inferInstance : Monoid.FG Γ)
  letI : Finite a := fin
  choose d hd using fun g : a => one_generator σ τ ρ c eq (b g.val) x f
  obtain ⟨B,hB⟩ := (Set.finite_range d).bddAbove
  refine ⟨max B 0,generator_bound σ τ b db x f a gen _ (le_max_right B 0) ?_⟩
  intro g h u v
  let t : a := ⟨g,h⟩
  exact (hd t u v).trans ((hB (Set.mem_range_self t)).trans (le_max_left B 0))

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
