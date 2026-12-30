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

public import LeanK6.Moduli.Stacks.Properness.Powers
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Algebraic.UltrapowerBounds
open Filter Topology

variable {α : Type} (u : Ultrafilter α)

def Limited (x : Power u ℂ) : Prop :=
  ∃ f : α → ℂ, proj u f = x ∧ ∃ r : ℝ, 0 ≤ r ∧ ∀ᶠ i in (u : Filter α), ‖f i‖ ≤ r

theorem limited_proj (f : α → ℂ) : Limited u (proj u f) ↔
    ∃ r : ℝ, 0 ≤ r ∧ ∀ᶠ i in (u : Filter α), ‖f i‖ ≤ r := by
  refine ⟨?_,fun h => ⟨f,rfl,h⟩⟩
  rintro ⟨g,h,r,hr,hg⟩
  exact ⟨r,hr,(((proj_eq u).mp h).and hg).mono fun _ k => k.1 ▸ k.2⟩

theorem limited_const (z : ℂ) : Limited u (algebraMap ℂ (Power u ℂ) z) :=
  ⟨fun _ => z,rfl,‖z‖,norm_nonneg _,Eventually.of_forall fun _ => le_rfl⟩

def integers : ValuationSubring (Power u ℂ) where
  carrier := {x | Limited u x}
  zero_mem' := (map_zero (algebraMap ℂ (Power u ℂ))) ▸ limited_const u 0
  one_mem' := (map_one (algebraMap ℂ (Power u ℂ))) ▸ limited_const u 1
  add_mem' := by
    rintro _ _ ⟨f,rfl,r,hr,hf⟩ ⟨g,rfl,s,hs,hg⟩
    exact ⟨f + g,map_add _ _ _,r+s,add_nonneg hr hs,(hf.and hg).mono fun i h =>
      (norm_add_le (f i) (g i)).trans (add_le_add h.1 h.2)⟩
  mul_mem' := by
    rintro _ _ ⟨f,rfl,r,hr,hf⟩ ⟨g,rfl,s,hs,hg⟩
    exact ⟨f * g,map_mul _ _ _,r*s,mul_nonneg hr hs,(hf.and hg).mono fun i h =>
      (norm_mul_le (f i) (g i)).trans (mul_le_mul h.1 h.2 (norm_nonneg _) hr)⟩
  neg_mem' := by
    rintro _ ⟨f,rfl,r,hr,hf⟩
    exact ⟨-f,map_neg _ _,r,hr,hf.mono fun i h => (norm_neg (f i)).le.trans h⟩
  mem_or_inv_mem' := by
    intro x
    obtain ⟨f,rfl⟩ := onto u x
    rcases u.em (fun i => ‖f i‖ ≤ 1) with h|h
    · exact Or.inl ⟨f,rfl,1,zero_le_one,h⟩
    · exact Or.inr ⟨f⁻¹,rfl,1,zero_le_one,h.mono fun i hi =>
        (norm_inv (f i)).le.trans (inv_le_one_of_one_le₀ (le_of_not_ge hi))⟩

theorem constants (z : ℂ) : algebraMap ℂ (Power u ℂ) z ∈ integers u := limited_const u z

theorem bounded (f : α → ℂ) : proj u f ∈ integers u ↔
    ∃ r : ℝ, 0 ≤ r ∧ ∀ᶠ i in (u : Filter α), ‖f i‖ ≤ r :=
  limited_proj u f

theorem mem_of_tendsto {f : α → ℂ} {z : ℂ} (hf : Tendsto f (u : Filter α) (𝓝 z)) :
    proj u f ∈ integers u :=
  (bounded u f).mpr ⟨‖z‖+1,add_nonneg (norm_nonneg _) zero_le_one,
    (hf.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))).mono fun _ h => le_of_lt h⟩

end LeanK6.Divisibility.Algebraic.UltrapowerBounds
end
