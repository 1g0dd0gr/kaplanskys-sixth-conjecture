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

public import LeanK6.LinkInvariants.HeightIntervals.Stack

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Slabs
open LinkPosition Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

open Braiding LeanK6.Statements.Links Layering CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 160000
variable {C : Type}
variable {color : V → C} {D R K L A : V → ℤ} {s s' r r' l l' : List V}
    {es fs : List (Event V)}

variable {m : Move V}

theorem at_bare (F : V → Ends C) (m : Move V)
    (p : Tangle C (block F m.src) (block F m.tgt)) :
    Matches (translate (surround F (bare m) p)) (translate p) := by
  refine (translate_surround F (bare m) p).trans (.of_eq ?_)
  change 𝟙 (1 : Row C) ⊚ translate p ⊚ 𝟙 (1 : Row C) = translate p
  rw [nil_both,both_nil]

theorem on_step {p} (g : Picture σ y color K [bare m] s r p) :
    s = m.src ∧ r = m.tgt ∧ ∃ u, Primitive σ y color m u ∧
      Matches (translate p) (translate (adjusted (label σ y color) K m u)) := by
  cases g with
  | step _ f g =>
    cases g
    refine ⟨by simp [Event.src,bare],by simp [Event.tgt,bare],_,f,?_⟩
    rw [stack,wires,Category.comp_id]
    exact at_bare _ m _

theorem empty_words {p} (g : Picture σ y color K [] s r p) :
    s = r ∧ HEq p (Tangle.wires (row (label σ y color) s)) := by
  cases g
  exact ⟨rfl,HEq.rfl⟩

theorem no_actions {p q a b}
    (g : Picture σ y color K [] s r p) (h : Picture σ y color L [] s' r' q)
    (f : Swaps σ y color D s s' a) (f' : Swaps σ y color R r r' b)
    (e : s = s') : Square A a b p q := by
  cases g
  cases h
  subst s'
  rw [Square,crossTo_wires f,crossTo_wires f',wires,Category.id_comp,Category.comp_id]

theorem word_empty (F : V → Ends C) (K : V → ℤ) (i : V) (h : edgeLog K i = []) :
    curlWord (F i) (curlSigns (K i)) = .wires _ := by
  have q : curlSigns (K i) = [] := List.map_eq_nil_iff.mp h
  rw [q,curlWord]

theorem decoration (F : V → Ends C) (K : V → ℤ) (m : Move V)
    (p : Tangle C (block F m.src) (block F m.tgt)) :
    translate (adjusted F K m p) = translate p ≫ translate (decorate F K m).wires := by
  unfold adjusted
  split
  next h =>
    rw [List.isEmpty_iff] at h
    suffices e : translate (decorate F K m).wires = 𝟙 _ by rw [e,Category.comp_id]
    cases m with
    | birth _ i j =>
      simp only [decorate,List.append_eq_nil_iff] at h
      simp only [decorate,word_empty F K i h.1,word_empty F K j h.2]
      exact (translate_eq (Isotopic.wires_beside _ _)).trans (wires _)
    | pass _ _ j => rw [show (decorate F K (.pass _ _ j)).wires = .wires _ from word_empty F K j h,wires]
    | _ => exact wires _
  exact stack _ _

theorem exchange_two {p} (h : Swaps σ y color R [i,j] [j,i] p) (o : Bool)
    (u : Exchange R (.cross i j o)) :
    translate p = cross o (strandAt σ y color i) (strandAt σ y color j) := by
  have hu : ∃ w, Primitive σ y color (.cross i j o) w ∧
      translate w = cross o (strandAt σ y color i) (strandAt σ y color j) := by
    cases o
    · exact ⟨_,.under _ _,negative _ _⟩
    exact ⟨_,.over _ _,positive _ _⟩
  obtain ⟨w,hw,he⟩ := hu
  have s : Swaps σ y color R [i,j] [j,i] (surround (label σ y color) (bare (.cross i j o)) w) :=
    .single (bare (.cross i j o)) hw u
  exact (translate_eq (h.unique s)).trans ((at_bare _ _ _).eq.trans he)

end LeanK6.Divisibility.Slabs
end

