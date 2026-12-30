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

public import LeanK6.LinkInvariants.ColoredTangles.Components
public import LeanK6.LinkInvariants.Colorings.Additivity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.ColorExpansion
open LeanK6.Statements LeanK6.Statements.Links Ends Tangle
open Tints LinkPosition
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
variable {C D V : Type} {π : C → D}
    {a b c d e : Ends D} {A B E F X Y Z : Ends C}

open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Ribbon Colors

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {δ : Fin n → ℕ} {N : D → ℕ}
    {ρ : J ≃ₐ[K] SplitAlg K δ} {P : ∀ i, J →ₐ[K] Matrix (Fin (N i)) (Fin (N i)) K}
    (S : ∀ i, Summands ρ (P i))

abbrev Copies := Σ i, (S i).copies.base

def old (j : Copies S) : D := j.1

def atom (j : Copies S) : Fin n := (S j.1).color j.2

def detailed : (a : Ends D) → Index S a → Ends (Copies S)
  | .empty, _ => .empty
  | .strand i o, j => .strand ⟨i,j⟩ o
  | .beside a b, j => .beside (detailed a j.1) (detailed b j.2)

theorem original (a : Ends D) (j : Index S a) :
    Label (old S) a (detailed S a j) := by
  induction a with
  | empty => exact .nil
  | strand i o => exact .one (⟨i,j⟩ : Copies S) i o rfl
  | beside _ _ i k => exact .pair (i j.1) (k j.2)

theorem atomic (a : Ends D) (j : Index S a) :
    Label (atom S) (simple S a j) (detailed S a j) := by
  induction a with
  | empty => exact .nil
  | strand i o => exact .one (⟨i,j⟩ : Copies S) _ o rfl
  | beside _ _ i k => exact .pair (i j.1) (k j.2)

theorem distinct (a : Ends D) : Function.Injective (detailed S a) := by
  induction a with
  | empty => exact fun i j _ => Subsingleton.elim (α:=Unit) i j
  | strand c o =>
    intro i j p
    exact eq_of_heq (Sigma.mk.inj (Ends.strand.inj p).1).2
  | beside _ _ i j =>
    intro x y p
    obtain ⟨a,b⟩ := Ends.beside.inj p
    exact Prod.ext (i a) (j b)

theorem complete {u : Ends (Copies S)} (h : Label (old S) a u) :
    ∃ j, detailed S a j = u := by
  induction h with
  | nil => exact ⟨(),rfl⟩
  | one i j o e =>
    subst j
    exact ⟨i.2,rfl⟩
  | pair a b x y =>
    obtain ⟨i,rfl⟩ := x
    obtain ⟨j,rfl⟩ := y
    exact ⟨(i,j),rfl⟩

abbrev Lift (f : Tangle D a b) (i : Index S a) (j : Index S b) :=
  {t : Tangle (Copies S) (detailed S a i) (detailed S b j) // Tint (old S) f t}

def Enumerates (f : Tangle D a b) (i : Index S a) (j : Index S b)
    (g : Colorings (simple S a i) (simple S b j)) : Prop :=
  ∃ e : g.labelings.base ≃ Lift S f i j, ∀ k, Tint (atom S) (g.diagram k) (e k).val

end LeanK6.Divisibility.ColorExpansion
end

