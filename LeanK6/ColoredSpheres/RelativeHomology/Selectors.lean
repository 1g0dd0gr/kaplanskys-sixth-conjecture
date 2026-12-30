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

public import LeanK6.ColoredSpheres.RelativeHomology.Separate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

noncomputable section
open Module LinearMap
namespace LeanK6.PeriodMaps.Selection
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3600
universe u v w
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I]
variable {V : Type w} [AddCommGroup V] [Module k V]
variable (A : (I → k) → Module.End k V) (α : I → ℕ)

def Spanned : Prop :=
  Submodule.span k {z | ∃ α, z ∈ fiber A α} = ⊤

theorem Spanned.induction (h : Spanned A) (P : V → Prop) (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x+y)) (hsmul : ∀ c : k, ∀ x, P x → P (c • x))
    (he : ∀ β, ∀ x ∈ fiber A β, P x) (z : V) : P z := by
  have hz : z ∈ Submodule.span k {z | ∃ α, z ∈ fiber A α} := by rw [h]; exact trivial
  induction hz using Submodule.span_induction with
  | mem x h => obtain ⟨β,hβ⟩ := h; exact he β x hβ
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx

theorem Spanned.expansion (h : Spanned A) (z : V) :
    ∃ s : Finset (I → ℕ), ∀ t : Finset (I → ℕ), s ⊆ t →
      ∑ β ∈ t, take A β z = z := by
  classical
  induction z using Spanned.induction A h with
  | h0 => exact ⟨∅,fun _ _ => by simp⟩
  | hadd x y hx hy =>
    obtain ⟨s,hx⟩ := hx
    obtain ⟨t,hy⟩ := hy
    refine ⟨s ∪ t,?_⟩
    intro u hu
    rw [Finset.union_subset_iff] at hu
    simp only [map_add,Finset.sum_add_distrib,hx u hu.1,hy u hu.2]
  | hsmul c x hx =>
    obtain ⟨s,hx⟩ := hx
    refine ⟨s,fun t ht => ?_⟩
    simp only [map_smul,← Finset.smul_sum,hx t ht]
  | he β x hx =>
    refine ⟨{β},fun t ht => ?_⟩
    rw [Finset.sum_eq_single β,take_eq A β x hx]
    · exact fun γ _ hne => take_ne A γ x hne hx
    · exact fun h => (h (ht (Finset.mem_singleton_self β))).elim

theorem Spanned.span (h : Spanned A) (D : Submodule k V)
    (hs : ∀ x ∈ D, ∀ β, take A β x ∈ D) :
    D ≤ Submodule.span k {x | x ∈ D ∧ ∃ β, x ∈ fiber A β} := by
  intro x hx
  obtain ⟨s,hh⟩ := h.expansion A x
  rw [← hh s (Finset.Subset.refl s)]
  exact Submodule.sum_mem _ fun β _ => Submodule.subset_span ⟨hs x hx β,β,take_mem A β x⟩

theorem Spanned.natural (h : Spanned A) {W : Type*} [AddCommGroup W] [Module k W]
    (B : (I → k) → Module.End k W) (f : V →ₗ[k] W)
    (hf : ∀ t x, f (A t x) = B t (f x)) (z : V) :
    f (take A α z) = take B α (f z) := by
  induction z using Spanned.induction A h with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add,hx,hy]
  | hsmul c x hx => simp only [map_smul,hx]
  | he β x hx =>
    have hx' : f x ∈ fiber B β := by
      intro t
      rw [← hf t x,hx t,map_smul]
    by_cases he : α = β
    · subst β; rw [take_eq A α x hx,take_eq B α (f x) hx']
    · rw [take_ne A α x he hx,take_ne B α (f x) he hx',map_zero]

end LeanK6.PeriodMaps.Selection

