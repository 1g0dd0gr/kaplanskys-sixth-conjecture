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

public import LeanK6.TensorNorms.Orthogonality.OrthogonalProjection

@[expose] public section

/-!
# Insertion and projection estimates along flags

Restriction and quotient preserve a lower norm bound for an ambient map respecting the
given subspaces. The bound includes the possible loss from the final projection of
§6.2.
-/

noncomputable section
namespace LeanK6.Flag
open LeanK6.Orthogonal

variable {K U V W Z : Type*} [Field K]
variable [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
variable {s : U → WithTop ℝ} {t : V → WithTop ℝ}
variable {a : W → WithTop ℝ} {b : Z → WithTop ℝ}
variable {f : U →ₗ[K] V} {g : W →ₗ[K] Z} {c : ℝ}

/-- Cost c is allowed to be negative. -/
def Gain (c : ℝ) (s : U → WithTop ℝ) (t : V → WithTop ℝ) (f : U →ₗ[K] V) : Prop :=
  ∀ x, (c : WithTop ℝ) + s x ≤ t (f x)

/-- Ambient compositional estimate, for instance from the gauge of
a word morphism acting on the regular presentation. -/
theorem gain_of_composition (v : WithTop ℝ) (hv : (c : WithTop ℝ) ≤ v)
    (h : ∀ x, v + s x ≤ t (f x)) : Gain c s t f :=
  fun x => (add_le_add hv le_rfl).trans (h x)

theorem Gain.at_zero (h : Gain 0 s t f) (x : U) : s x ≤ t (f x) := by
  simpa only [WithTop.coe_zero,zero_add] using h x

/-- A pair of restriction squares. The embeddings need not be assumed
injective for the inequality itself. -/
theorem Gain.restrict (h : Gain c s t f) (i : W →ₗ[K] U) (j : Z →ₗ[K] V)
    (square : ∀ x, j (g x) = f (i x)) : Gain c (s ∘ i) (t ∘ j) g := by
  intro x
  simpa only [Function.comp_apply,square] using h (i x)

/-- A pair of quotient squares. A maximizing representative on the input side maps to an
admissible representative on the output side. -/
theorem Gain.quotient (h : Gain c s t f) {i : U →ₗ[K] W} {j : V →ₗ[K] Z}
    (hi : IsQuotient i s a) (hj : IsQuotient j t b)
    (square : ∀ x, j (f x) = g (i x)) : Gain c a b g := by
  intro y
  obtain ⟨x,rfl,hx⟩ := (hi y).2
  rw [← hx,← square]
  exact (h x).trans (hj.le (f x))

/-- Descent through a subquotient. For a finite sequence of refinements the subspaces are
the final numerator flags and the maps are the projections to the selected cell. -/
theorem Gain.subquotient (h : Gain c s t f)
    (P : Submodule K U) (Q : Submodule K V)
    (i : P →ₗ[K] W) (j : Q →ₗ[K] Z)
    (hi : IsQuotient i (fun x : P => s x) a)
    (hj : IsQuotient j (fun y : Q => t y) b)
    (preserves : ∀ x : P, f x ∈ Q)
    (square : ∀ x : P, j ⟨f x,preserves x⟩ = g (i x)) :
    Gain c a b g := by
  intro y
  obtain ⟨x,rfl,hx⟩ := (hi y).2
  rw [← hx,← square]
  exact (h x).trans (hj.le ⟨f x,preserves x⟩)

/-- A test vector in the quotient bounds the output by applying the projection to
representatives. -/
theorem Gain.represents (h : Gain c s t f) {i : U →ₗ[K] W}
    (hi : IsQuotient i s a)
    (image : ∀ x, t (f x) ≤ b (g (i x))) : Gain c a b g := by
  intro y
  obtain ⟨x,rfl,hx⟩ := (hi y).2
  rw [← hx]
  exact (h x).trans (image x)

end LeanK6.Flag
