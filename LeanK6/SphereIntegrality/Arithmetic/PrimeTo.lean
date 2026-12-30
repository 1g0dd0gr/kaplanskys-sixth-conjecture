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

public import LeanK6.SphereIntegrality.Arithmetic.Core

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! If specialization induces the usual prime-to-r isomorphism on
profinite completions, then a fixed finite collection of lisse
representations factors through it for all sufficiently large r. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Prof
variable {G Δ V X : Type*} [Group G] [Group Δ] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {l : ℕ} [Fact l.Prime] (σ : ℂ ≃+* PadicAlgCl l)

def PrimeTo (r : ℕ) (sp : G →* Δ) :=
  ∀ H : OpenNormalSubgroup G, ¬ r ∣ Nat.card (G ⧸ H.toSubgroup) → sp.ker ≤ H.toSubgroup

namespace Congruence
variable {I : Type*} [Fintype I] [DecidableEq I]
  (ρ : G →* Matrix I I (PadicAlgCl l)) (c : Continuous ρ)

include c in
theorem separates (g : G) (h : ∀ d : Radius, g ∈ deep ρ c d) : ρ g = 1 := by
  apply sub_eq_zero.mp
  apply Matrix.ext
  intro i j
  rw [Matrix.zero_apply]
  by_contra ne
  have p := norm_pos_iff.mpr ne
  let d : Radius := ⟨min 1 ‖(ρ g - 1) i j‖, lt_min zero_lt_one p, min_le_left _ _⟩
  have hd : g ∈ level ρ c d := (level ρ c d).toSubgroup.normalCore_le (h d)
  exact (hd.1 i j).not_ge (min_le_right _ _)

end Congruence
open Congruence

def cutoff (ρ : G →* End ℂ V) (c : Lisse σ ρ) :=
  max l (Nat.card (G ⧸ (deep ((matrixAt σ V).toMonoidHom.comp ρ)
    ((lisse_iff σ ρ).mp c) first).toSubgroup))

theorem factors (ρ : G →* End ℂ V) (c : Lisse σ ρ) {r : ℕ} [Fact r.Prime]
    (large : cutoff σ ρ c < r) (sp : G →* Δ) (h : PrimeTo r sp) :
    sp.ker ≤ ρ.ker := by
  let f := (matrixAt σ V).toMonoidHom.comp ρ
  have cf : Continuous f := (lisse_iff σ ρ).mp c
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply (matrixAt σ V).injective
  rw [map_one]
  exact separates f cf g (fun d => h (deep f cf d)
    (prime_quotient f cf d r (lt_of_le_of_lt (le_max_left _ _) large)
      (lt_of_le_of_lt (le_max_right _ _) large)) hg)

theorem factors_family [Finite X] (ρ : X → G →* End ℂ V) (c : ∀ x, Lisse σ (ρ x)) :
    ∃ N : ℕ, ∀ r : ℕ, ∀ [Fact r.Prime], N < r →
      ∀ (Δ : Type) [Group Δ] (sp : G →* Δ), PrimeTo r sp → ∀ x, sp.ker ≤ (ρ x).ker := by
  obtain ⟨N,hN⟩ := Set.finite_range (fun x => cutoff σ (ρ x) (c x)) |>.bddAbove
  exact ⟨N,fun r _ hr Δ _ sp h x => factors σ (ρ x) (c x)
    ((hN (Set.mem_range_self x)).trans_lt hr) sp h⟩

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
