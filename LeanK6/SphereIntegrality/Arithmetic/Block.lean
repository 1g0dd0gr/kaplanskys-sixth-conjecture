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

public import LeanK6.SphereIntegrality.Arithmetic.TriangularBound

@[expose] public section

/-! # Continuous extension of a triangular representation

In a product of generators the off-diagonal coefficient is a sum of
terms with one differentiated generator between two ordinary operators.
The ordinary operators come from a compact space. Each summand is
therefore bounded independently of the word, and the ultrametric
inequality gives the same bound on their sum.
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

include c eq in
theorem triangular_bound [Monoid.FG Γ] (x : V × V) (f : Dual ℂ (V × V)) :
    ∃ B : ℝ, ∀ g : Γ, ‖σ (f (block τ b db g x))‖ ≤ B := by
  let f₁ := f.comp (LinearMap.inl ℂ V V)
  let f₂ := f.comp (LinearMap.inr ℂ V V)
  obtain ⟨P,hp⟩ := ordinary_bound σ τ ρ c eq x.1 f₁
  obtain ⟨Q,hq⟩ := ordinary_bound σ τ ρ c eq x.2 f₂
  obtain ⟨R,hr⟩ := differential_bound σ τ b db ρ c eq x.2 f₁
  refine ⟨max (max P R) Q, fun g => ?_⟩
  have decomp : block τ b db g x = LinearMap.inl ℂ V V (τ g x.1 + b g x.2) +
      LinearMap.inr ℂ V V (τ g x.2) := by
    obtain ⟨u,v⟩ := x
    simp [block_apply]
  rw [decomp, map_add, map_add]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  refine max_le_max ?_ (hq g)
  change ‖σ (f₁ (τ g x.1 + b g x.2))‖ ≤ _
  rw [map_add, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hp g) (hr g))

theorem block_source [Monoid.FG Γ] (ρ : Completion Γ →* End ℂ V) (c : Lisse σ ρ)
    (τ : Γ →* End ℂ V) (eq : ρ.comp (iota Γ) = τ)
    (b : Γ → End ℂ V) (db : Differential τ b) : IntegralSource σ (block τ b db) := by
  let e := finBasis ℂ (V × V)
  let I := Fin (finrank ℂ (V × V))
  choose d hd using fun t : I × I =>
    triangular_bound σ τ b db ρ c eq (e t.2) (e.coord t.1)
  obtain ⟨B, hb⟩ := (Set.finite_range d).bddAbove
  refine ⟨e,B,fun g i j => ?_⟩
  rw [LinearMap.toMatrix_apply]
  exact (hd (i,j) g).trans (hb (Set.mem_range_self _))

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
