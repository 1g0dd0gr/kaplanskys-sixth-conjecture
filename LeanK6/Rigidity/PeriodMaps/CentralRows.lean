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

public import LeanK6.Rigidity.PeriodMaps.BasedRestriction
public import LeanK6.Rigidity.PeriodMaps.SumNaturality
public import LeanK6.ColoredSpheres.RelativeHomology.HitMove
public import LeanK6.Rigidity.PeriodMaps.Complementary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 6700
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 5900

/-! §§4.1–4.2. Construct the input for simultaneous descent from one
original cocycle and the based maps of the central variables.
The selected fibers are exactly the uncut blocks. The remaining
summands carry the zero primitive. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module Cochain
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open Canonical

variable {k : Type} [Field k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {ι : Type} [DecidableEq ι] (C : ι → Label k J) (T : Crossing k J)
  (m : ℕ) (α : ι → ℕ)
  {E : Type} [AddCommGroup E] [Module k E] {G : Type*} [Group G]
  (u : Period k G (Dual k E)) (H X : Type) [Group H]

local notation "P" => pieces C T m
local notation "A" => multiAction C T m
local notation "W" => fun i => invSpace (Action.src A i)

structure CentralRows where
  a : ∀ i, BasedRestriction u H (Dual k (W i))
  L : ∀ i, H1 (a i).T →ₗ[k] X → Dual k (W i)
  identify : ∀ i, hits C T m α i → ∃ v : W i ≃ₗ[k] E, (a i).fiber = v.toLinearMap.dualMap
  inactive : ∀ i, ¬hits C T m α i → (a i).T = 1 ∧ (a i).fiber = 0 ∧ L i = 0
  path : ∀ ⦃i j⦄ (f : (P).leaf i ≃ₗ[k] (P).leaf j) (hf : f ∈ (P).moves i j),
    hits C T m α i → Nonempty
      (Canonical.Comparison (a i) (a j) (MonoidHom.id H) (dualMove A f hf))
  natural : ∀ i j, hits C T m α i → hits C T m α j →
    SumNatural (ρ := (a j).T) (σ := (a i).T) (L j) (L i)

variable {C T m α u H X}

theorem CentralRows.onto (p : CentralRows C T m α u H X) (i : (P).index) (hi : hits C T m α i) :
    Function.Surjective (p.a i).fiber := by
  obtain ⟨v, hv⟩ := p.identify i hi
  rw [hv]
  exact LinearMap.dualMap_surjective_of_injective v.injective

theorem CentralRows.flat (p : CentralRows C T m α u H X)
    {i j} (f : (P).leaf i ≃ₗ[k] (P).leaf j) (hf : f ∈ (P).moves i j) :
    ∀ h z, dualMove A f hf ((p.a j).T h z) = (p.a i).T h (dualMove A f hf z) := by
  have e := hits_move C T m α hf
  by_cases hi : hits C T m α i
  · obtain ⟨c⟩ := p.path f hf hi
    exact c.intertwines (p.onto j (e.mp hi))
  · intro h z
    rw [(p.inactive i hi).1, (p.inactive j (mt e.mpr hi)).1]
    rfl

def CentralRows.primitive (p : CentralRows C T m α u H X) : Primitives A H X where
  p i := (p.a i).period
  L := p.L
  equiv := fun _ _ f hf => p.flat f hf
  prism := by
    intro i j f hf
    have e := hits_move C T m α hf
    by_cases hi : hits C T m α i
    · obtain ⟨c⟩ := p.path f hf hi
      exact ⟨_, c.prism⟩
    · refine ⟨0, ?_⟩
      intro h
      simp only [BasedRestriction.period, (p.inactive i hi).2.1,
        (p.inactive j (mt e.mpr hi)).2.1, LinearMap.zero_apply, map_zero, sub_zero, add_zero]
  shear := by
    intro i j f hf
    have e := hits_move C T m α hf
    by_cases hi : hits C T m α i
    · intro x y
      exact Prod.ext rfl (funext ((p.natural i j hi (e.mp hi)).shear (dualMove A f hf)
        (p.flat f hf) x y))
    · intro x y
      rw [(p.inactive i hi).2.2, (p.inactive j (mt e.mpr hi)).2.2]
      simp

end LeanK6.PeriodMaps.Family
