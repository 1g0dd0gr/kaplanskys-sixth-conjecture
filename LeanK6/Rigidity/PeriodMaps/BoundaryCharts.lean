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

public import LeanK6.Rigidity.PeriodMaps.Detection
public import LeanK6.Rigidity.PeriodMaps.ChordMotion
public import LeanK6.Rigidity.PeriodMaps.BoundaryForms

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 5900
set_option synthInstance.maxHeartbeats 150000

/-! Boundary detection in the genus-zero setting of §4.5.

This proves the normalized-boundary injection from geometric data
on lifts of the adjacent pair strata. The hypotheses on the primitive
express its deck transformation law and harmonic naturality, with
no injectivity assumption on any cohomology map. -/
noncomputable section
namespace LeanK6.PeriodMaps.Detection
open Cochain Canonical

structure Pairs (n : ℕ) where
  index : Type
  [nonempty : Nonempty index]
  selected : Selection (Fin n) index

attribute [instance] Pairs.nonempty

def consecutive (n : ℕ) (hn : 5 ≤ n) : Pairs n := by
  by_cases h : n = 5
  · subst n
    exact { index := Fin 5, selected := pentagon }
  · exact { index := Fin 3, selected := large n (by omega) }

variable {n : ℕ}

def component (hn : 5 ≤ n) (p : Pairs n) (i : p.index) : Partition n := by
  let z : Fin n := ⟨0, by omega⟩
  let s := p.selected.cut i
  have size : s.card = 2 := p.selected.pair i
  by_cases hz : z ∈ s
  · exact ⟨s, size.ge, by omega, fun x hx => (show z = x from Fin.ext hx.symm) ▸ hz⟩
  · have hsize : sᶜ.card = n - 2 := by rw [Finset.card_compl, size, Fintype.card_fin]
    exact ⟨sᶜ, by omega, by omega, fun x hx => Finset.mem_compl.mpr
      ((show z = x from Fin.ext hx.symm) ▸ hz)⟩

variable {k G E : Type} [Field k] [Group G] [AddCommGroup E] [Module k E]
  {J : Partition n → Type} [∀ i, Group (J i)] (hn : 5 ≤ n)
  (ρ : G →* Module.End k E) (f : ∀ i, J i →* G)
local notation "ι" => Pairs.index (consecutive n hn)
local notation "d" => component hn (consecutive n hn)
local notation "S" => Pairs.selected (consecutive n hn)

/-- The diagonal chord indices also permit the marking rotations. -/
structure BoundaryCharts where
  X : Type
  [action : MulAction G X]
  Y : ι → Type
  [inh : ∀ i, Nonempty (Y i)]
  lift : ∀ i, Y i → X
  motions : Motions n G
  meet : ∀ i j, Disjoint ((S).cut i) ((S).cut j) → ∃ y z, lift i y = lift j z
  off : ∀ i a b, a ∉ (S).cut i → b ∉ (S).cut i →
    ∀ y, ∃ z, lift i z = motions.chord a b • lift i y
  primitive : Z ρ → X → E
  deck : ∀ z g x, primitive z (g • x) = (rep ρ z).act g (primitive z x)
  boundary : ∀ i, H1 (ρ.comp (f (d i))) →ₗ[k] Y i → Y i → E
  natural : ∀ z i x y, primitive z (lift i x) - primitive z (lift i y) =
    boundary i (restrict ρ (f (d i)) (Submodule.Quotient.mk z)) x y

attribute [instance] BoundaryCharts.action BoundaryCharts.inh

theorem boundary_injective (c : BoundaryCharts hn ρ f) : localKernel ρ f = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  rw [localKernel, Submodule.mem_iInf] at hu
  change cls (rep ρ z) = 0
  apply (class_zero _).mpr
  let U : ι → Set c.X := fun i => Set.range (c.lift i)
  have hU (i : ι) : (U i).Nonempty := Set.range_nonempty _
  have intersection (i j : ι) (h : Disjoint ((S).cut i) ((S).cut j)) :
      (U i ∩ U j).Nonempty := by
    obtain ⟨x, y, e⟩ := c.meet i j h
    exact ⟨c.lift i x, ⟨x, rfl⟩, ⟨y, e.symm⟩⟩
  refine principal_of_lifts S c.motions.chord c.motions.generated U hU intersection ?_ (rep ρ z)
    (c.primitive z) (c.deck z) ?_
  · rintro i a b ha hb _ ⟨x, rfl⟩
    exact c.off i a b ha hb x
  · rintro i _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    have zero : restrict ρ (f (d i)) (Submodule.Quotient.mk z) = 0 :=
      LinearMap.mem_ker.mp (hu (d i))
    apply sub_eq_zero.mp
    rw [c.natural, zero, map_zero]
    rfl

end LeanK6.PeriodMaps.Detection
