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

public import LeanK6.LinkInvariants.PrismDecomposition.Clip

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Prism
open CategoryTheory LeanK6.Statements.Links
open Movies Bands Strands LinkApprox LinkPosition Set
open Braiding (Row cells flatten)
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 6400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000
variable {C D V : Type} {a b c d : Row C} {A B E F : Ends C}
    {L R h k m x z t u : ℝ} {l r f g : Lineup C} {P Q : Pattern C}

variable {σ : Equiv.Perm V} {ξ η ζ : V → ℝ} {col : V → C} {i j v : V}
    {e : Event V} {es : List (Event V)} {w : Move V} {s t : List V}

structure Gap (σ : Equiv.Perm V) (η : V → ℝ) (h k : ℝ) (s : List V) : Prop where
  proper : h < k
  missing : ∀ i, η i ∉ Ioo h k
  covers : ∀ i, i ∈ s ↔ Below σ η i k ∧ Above σ η i h

theorem before_gap (u : Slice σ ξ η h s) (a : h < k) (g : LinkPosition.Clear σ ξ η k h) :
    Gap σ η h k s := by
  refine ⟨a,fun i b => g _ (.inl ⟨b.1.le,b.2⟩) (.inl ⟨i,rfl⟩),fun i => ?_⟩
  rw [u.mem,active_iff,g.below a]

theorem after_gap (u : Slice σ ξ η k s) (a : h < k) (g : LinkPosition.Clear σ ξ η h k) :
    Gap σ η h k s := by
  refine ⟨a,fun i b => g _ (.inr ⟨b.1,b.2.le⟩) (.inl ⟨i,rfl⟩),fun i => ?_⟩
  rw [u.mem,active_iff,g.above a]

theorem Gap.upward (u : Gap σ η h k s) (hi : i ∈ s) (v : η i < η (σ i)) :
    η i ≤ h ∧ k ≤ η (σ i) := by
  obtain ⟨a,b⟩ := (u.covers i).mp hi
  exact ⟨le_of_not_gt fun e => u.missing i ⟨e,a.elim id (v.trans ·)⟩,
    le_of_not_gt fun e => u.missing (σ i) ⟨b.elim (·.trans v) id,e⟩⟩

theorem Gap.downward (u : Gap σ η h k s) (hi : i ∈ s) (v : η (σ i) < η i) :
    η (σ i) ≤ h ∧ k ≤ η i := by
  obtain ⟨a,b⟩ := (u.covers i).mp hi
  exact ⟨le_of_not_gt fun e => u.missing (σ i) ⟨e,a.elim (v.trans ·) id⟩,
    le_of_not_gt fun e => u.missing i ⟨b.elim id (·.trans v),e⟩⟩

variable {c : C} {p q : E3}

theorem Gap.member (u : Gap σ η h k s) (n : η i ≠ η (σ i))
    (d : line (col i) (joint ξ η ζ i) (joint ξ η ζ (σ i)) c p q)
    (w : included (up σ η i) h k (p 1)) : i ∈ s := by
  obtain ⟨_,⟨t,v,rfl⟩,_⟩ := d
  rw [mix_coord,lift_one] at w
  apply (u.covers i).mpr
  rcases lt_or_gt_of_ne n with e|e
  · simp only [included,LinkPosition.up,decide_eq_true e,ite_true] at w
    have x := (height_rises e).monotone v.1
    have y := height_rises e v.2
    have b : η i ≤ coord σ η i t := by simpa [coord] using x
    have a : coord σ η i t < η (σ i) := by simpa [coord] using y
    exact ⟨.inl (b.trans_lt w.2),.inr (w.1.trans_lt a)⟩
  · simp only [included,LinkPosition.up,decide_eq_false e.not_gt,Bool.false_eq_true,ite_false] at w
    have x := (height_falls e).antitone v.1
    have y := height_falls e v.2
    have b : coord σ η i t ≤ η i := by simpa [coord] using x
    have a : η (σ i) < coord σ η i t := by simpa [coord] using y
    exact ⟨.inr (a.trans_le w.2),.inl (w.1.trans_le b)⟩

end LeanK6.Divisibility.Prism
end

