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

public import LeanK6.SphereIntegrality.HarmonicMaps.Bary

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Extension of convex functions

A Lipschitz function which is convex on a convex set of a Hadamard space
extends to a Lipschitz convex function on the whole space. So the functions
which are only defined where a map splits can be used in the inequalities of
harmonic maps. -/
noncomputable section
namespace HarmonicMaps
open Hadamard

variable {Y : Type*} [MetricSpace Y] [Hadamard Y]

/-- The extension of convex functions. -/
theorem extend_conv {C : Set Y} (hC : Conv C) (ne : C.Nonempty) {F : Y → ℝ} {L : ℝ} (L0 : 0 ≤ L)
    (lip : ∀ x ∈ C, ∀ y ∈ C, |F x-F y| ≤ L*dist x y) (conv : ∀ x ∈ C, ∀ y ∈ C, F (mid x y) ≤ (F x+F y)/2) :
    ∃ G : Y → ℝ, ConvFun G ∧ (∀ x y, |G x-G y| ≤ L*dist x y) ∧ ∀ x ∈ C, G x = F x := by
  have : Nonempty C := ne.to_subtype
  obtain ⟨c₀, h₀⟩ := ne
  let G (p : Y) : ℝ := ⨅ c : C, (F c+L*dist p c)
  have bdd (p : Y) : BddBelow (Set.range fun c : C => F c+L*dist p c) := by
    refine ⟨F c₀-L*dist p c₀, ?_⟩
    rintro _ ⟨c, rfl⟩
    have h := (abs_le.mp (lip c c.2 c₀ h₀)).1
    have t := mul_le_mul_of_nonneg_left (dist_triangle (c : Y) p c₀) L0
    rw [mul_add, dist_comm (c : Y) p] at t
    simp only
    linarith
  have le (p : Y) {c : Y} (hc : c ∈ C) : G p ≤ F c+L*dist p c := ciInf_le (bdd p) (⟨c, hc⟩ : C)
  have one (p q : Y) : G p ≤ G q+L*dist p q := by
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun c => ?_
    have t := mul_le_mul_of_nonneg_left (dist_triangle p q c) L0
    rw [mul_add] at t
    have := le p c.2
    linarith
  refine ⟨G, fun p q => ?_, fun p q => abs_sub_le_iff.mpr ⟨by linarith [one p q], ?_⟩, fun x hx => ?_⟩
  · refine le_of_forall_pos_le_add fun ε ε0 => ?_
    obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (G p) ε0)
    obtain ⟨d, hd⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (G q) ε0)
    have h₁ := le (mid p q) (hC c c.2 d d.2)
    have h₂ := conv c c.2 d d.2
    have h₃ := mul_le_mul_of_nonneg_left (mid_dist_mid p c q d) L0
    linarith
  · have := one q p
    rw [dist_comm] at this
    linarith
  · refine le_antisymm (by simpa using le x hx) (le_ciInf fun c => ?_)
    have := (abs_le.mp (lip x hx c c.2)).2
    linarith

end HarmonicMaps
