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

public import LeanK6.LinkInvariants.PrismDecomposition.Gap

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

variable {c : C} {p q : E3}

theorem Gap.clipped (u : Gap σ η h k s) (hi : i ∈ s) (n : η i ≠ η (σ i)) :
    oriented (tag σ η col i) (pinAt σ ξ η ζ i h) (pinAt σ ξ η ζ i k) c p q ↔
      line (col i) (joint ξ η ζ i) (joint ξ η ζ (σ i)) c p q ∧ included (up σ η i) h k (p 1) := by
  have f := coord_height n
  rw [pin_fraction _ _ n,pin_fraction _ _ n]
  rcases lt_or_gt_of_ne n with e|e
  · obtain ⟨a,b⟩ := u.upward hi e
    have mono := height_rises e
    simp only [oriented,tag,LinkPosition.up,decide_eq_true e,ite_true]
    apply clip_line
    · apply mono.le_iff_le.mp
      rw [f]
      simpa [coord] using a
    · apply mono.le_iff_le.mp
      rw [f]
      simpa [coord] using b
    · apply mono.lt_iff_lt.mp
      rw [f,f]
      exact u.proper
    intro x
    rw [mix_coord,lift_one]
    simp only [included,ite_true,mem_Ico]
    exact (and_congr (mono.le_iff_le.symm.trans (by rw [f]))
      (mono.lt_iff_lt.symm.trans (by rw [f])))
  · obtain ⟨a,b⟩ := u.downward hi e
    have anti := height_falls e
    simp only [oriented,tag,LinkPosition.up,decide_eq_false e.not_gt,Bool.false_eq_true,ite_false]
    apply clip_line
    · apply anti.le_iff_ge.mp
      rw [f]
      simpa [coord] using b
    · apply anti.le_iff_ge.mp
      rw [f]
      simpa [coord] using a
    · apply anti.lt_iff_gt.mp
      rw [f,f]
      exact u.proper
    intro x
    rw [mix_coord,lift_one]
    simp only [included,Bool.false_eq_true,ite_false,mem_Ico,mem_Ioc]
    rw [and_comm]
    exact (and_congr (anti.lt_iff_gt.symm.trans (by rw [f]))
      (anti.le_iff_ge.symm.trans (by rw [f])))

theorem panel_iff (s : List V) :
    panel σ ξ η ζ col h k s c p q ↔
      ∃ i ∈ s, oriented (tag σ η col i) (pinAt σ ξ η ζ i h) (pinAt σ ξ η ζ i k) c p q := by
  induction s with
  | nil =>
    simp only [panel,marksAt,List.map_nil,wires_nil]
    exact iff_of_false id (by simp)
  | cons i s ih =>
    simp only [panel,marksAt,List.map_cons,wires_cons] at ih ⊢
    change (_ ∨ _) ↔ _
    rw [ih]
    simp [pinAt]

theorem panel_eq (u : Gap σ η h k s) (n : ∀ i, η i ≠ η (σ i)) (ξ ζ : V → ℝ) (col : V → C) :
    panel σ ξ η ζ col h k s = piece σ ξ η ζ col h k := by
  funext c p q
  apply propext
  rw [panel_iff,piece]
  constructor
  · rintro ⟨i,hi,v⟩
    exact ⟨i,(u.clipped hi (n i)).mp v⟩
  rintro ⟨i,x,y⟩
  have hi := u.member (n i) x y
  exact ⟨i,hi,(u.clipped hi (n i)).mpr ⟨x,y⟩⟩

end LeanK6.Divisibility.Prism
end

