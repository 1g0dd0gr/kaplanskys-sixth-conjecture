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
# Bounding the off-diagonal term in products of generators
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
open Module Prof
open scoped Classical
set_option maxHeartbeats 88000
set_option synthInstance.maxSize 6100
set_option synthInstance.maxHeartbeats 42000

variable {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V]
    {p : ℕ} [Fact p.Prime] (σ : ℂ ≃+* PadicAlgCl p)
    (τ : Γ →* End ℂ V) (b : Γ → End ℂ V) (db : Differential τ b)

variable [FiniteDimensional ℂ V] (ρ : Completion Γ →* End ℂ V) (c : Lisse σ ρ)
    (eq : ρ.comp (iota Γ) = τ)

include db in
theorem generator_bound (x : V) (f : Dual ℂ V) (a : Set Γ)
    (gen : Submonoid.closure a = ⊤) (B : ℝ) (pos : 0 ≤ B)
    (bound : ∀ g ∈ a, ∀ u v : Γ, ‖σ (f (τ u (b g (τ v x))))‖ ≤ B) :
    ∀ g, ‖σ (f (b g x))‖ ≤ B := by
  let T (g u v : Γ) := σ (f (τ u (b g (τ v x))))
  have expansion (g h u v : Γ) :
      T (g*h) u v = T g u (h*v) + T h (u*g) v := by
    simp only [T,db g h,map_mul τ,LinearMap.add_apply,End.mul_apply,map_add]
  have whole (g : Γ) : ∀ u v, ‖T g u v‖ ≤ B := by
    have hg : g ∈ Submonoid.closure a := by rw [gen]; trivial
    induction hg using Submonoid.closure_induction with
    | mem g hg => exact bound g hg
    | one =>
      intro u v
      simp only [T,diff_one τ b db,LinearMap.zero_apply,map_zero,norm_zero]
      exact pos
    | mul g h _ _ left right =>
      intro u v
      rw [expansion]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (left u (h*v)) (right (u*g) v))
  intro g
  simpa only [T,map_one,End.one_apply] using whole g 1 1

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
