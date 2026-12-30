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

public import LeanK6.LinkInvariants.Braiding.Scan

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5200

namespace LeanK6.Divisibility.Braiding
open CategoryTheory LeanK6.Statements.Links
variable {C : Type}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {a b c d u v w x y z : Row C}

theorem neg_pre (t : C) (f : a ⟶ b) (g : b ⟶ neg t * c) :
    takeNeg t (f ≫ g) = (𝟙 (pos t) ⊚ f) ≫ takeNeg t g := by
  unfold takeNeg
  rw [← pad_left,Category.assoc]

theorem neg_post (t : C) (f : a ⟶ neg t * b) (g : b ⟶ c) :
    takeNeg t (f ≫ (𝟙 (neg t) ⊚ g)) = takeNeg t f ≫ g := by
  have h := interchange (cap t false) g
  rw [nil_both] at h
  unfold takeNeg
  erw [← pad_left,Category.assoc,← pair_pad,← h,Category.assoc]

theorem neg_back (t : C) (f : a ⟶ neg t * b) (x : Row C) :
    takeNeg t (b:=b*x) (f ⊚ 𝟙 x) = takeNeg t f ⊚ 𝟙 x := by
  unfold takeNeg
  erw [← pad_right,pad_pair, pad_mix]

namespace State

theorem up {f : a ⟶ w*b} (hf : State w f) : Up a ∧ Up b := by
  induction w using rows generalizing a b with
  | empty => exact ((state_one _).mp hf).up
  | cons t o w ih =>
    cases o
    · have h := ih ((state_neg t w f).mp hf)
      exact ⟨(up_mul.mp h.1).2,h.2⟩
    · have h := ih ((state_pos t w f).mp hf)
      exact ⟨h.1,(up_mul.mp h.2).1⟩

theorem pre {f : a ⟶ b} {g : b ⟶ w*c} (hg : State w g) (hf : Traced f) :
    State w (f ≫ g) := by
  induction w using rows generalizing a b c with
  | empty =>
    exact (state_one _).mpr (hf.thenDo ((state_one _).mp hg))
  | cons t o w ih =>
    cases o
    · apply (state_neg t w _).mpr
      erw [neg_pre t f (c:=w*c)]
      exact ih ((state_neg t w g).mp hg) (hf.front (up_pos t))
    · apply (state_pos t w _).mpr
      unfold takePos
      rw [Category.assoc]
      exact ih ((state_pos t w g).mp hg) hf

theorem post {f : a ⟶ w*b} {g : b ⟶ c} (hf : State w f) (hg : Traced g) :
    State w (f ≫ (𝟙 w ⊚ g)) := by
  induction w using rows generalizing a b c with
  | empty =>
    rw [nil_both]
    exact (state_one _).mpr (((state_one _).mp hf).thenDo hg)
  | cons t o w ih =>
    cases o
    · apply (state_neg t w _).mpr
      erw [pair_pad,neg_post t (b:=w*b) f _]
      exact ih ((state_neg t w f).mp hf) hg
    · apply (state_pos t w _).mpr
      unfold takePos
      erw [pair_pad, Category.assoc, natural, both_assoc, ← Category.assoc]
      exact ih ((state_pos t w f).mp hf) (hg.back (up_pos t))

theorem back {f : a ⟶ w*b} (hf : State w f) (hx : Up x) :
    State w (b:=b*x) (f ⊚ 𝟙 x) := by
  induction w using rows generalizing a b with
  | empty => exact (state_one _).mpr (((state_one _).mp hf).back hx)
  | cons t o w ih =>
    cases o
    · apply (state_neg t w _).mpr
      erw [neg_back t (b:=w*b) f]
      exact ih ((state_neg t w _).mp hf)
    · apply (state_pos t w _).mpr
      have h := (ih ((state_pos t w f).mp hf)).post
        ((Traced.braid (.cross true (up_pos t) hx)).front hf.up.2)
      unfold takePos at *
      erw [cross_right true (pos t) (w*b) x,← Category.assoc,pad_right,pair_pad]
      exact h

end State

end LeanK6.Divisibility.Braiding
end
