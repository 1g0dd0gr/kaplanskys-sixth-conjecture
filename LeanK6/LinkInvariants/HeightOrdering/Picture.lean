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
public import LeanK6.LinkInvariants.HeightOrdering.Local

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.Layering

open LeanK6.Divisibility.Braiding LeanK6.Statements.Links CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5500

variable {C : Type}

open LinkPosition (Move Event Primitive Runs Twisted Realizes row block label surround adjusted)

variable {V : Type*}

inductive Picture (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C) (k : V → ℤ) :
    List (Event V) → (s t : List V) →
      Tangle C (row (label σ y color) s) (row (label σ y color) t) → Prop where
  | wires (s : List V) : Picture σ y color k [] s s (.wires (row (label σ y color) s))
  | step (e : Event V) {es : List (Event V)} {t : List V} {p q}
      (action : Primitive σ y color e.move p)
      (rest : Picture σ y color k es e.tgt t q) :
      Picture σ y color k (e :: es) e.src t
        ((surround (label σ y color) e (adjusted (label σ y color) k e.move p)).stack q)

def Captures (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C) (k : V → ℤ)
    (es : List (Event V)) (s t : List V) {a b : Row C} (f : a ⟶ b) : Prop :=
  ∃ p, Picture σ y color k es s t p ∧ Matches f (translate p)

variable {σ : Equiv.Perm V} {x y z : V → ℝ} {color : V → C} {k depth : V → ℤ}
  {es fs : List (Event V)} {s t : List V} {log : List (V × Bool)}
  {a b c d : Row C} {f : a ⟶ b} {g : c ⟶ d}

theorem Picture.twisted {p} (h : Twisted σ x y z color k es s t p log) :
    Picture σ y color k es s t p := by
  induction h with
  | wires s => exact .wires s
  | step e _ act _ ih => exact .step e act ih

theorem Picture.realizes {p} (h : Realizes σ x y z color es s t p) :
    Picture σ y color 0 es s t p :=
  .twisted h.twist_zero

theorem Picture.runs {p} (h : Picture σ y color k es s t p) : Runs s es t := by
  induction h with
  | wires => rfl
  | step _ _ _ ih => exact ⟨rfl,ih⟩

theorem Picture.determined {p q} (h : Picture σ y color k es s t p)
    (h' : Picture σ y color k es s t q) : p = q := by
  induction h with
  | wires => cases h'; rfl
  | step e act _ ih =>
    cases h' with
    | step _ act' rest' => rw [act.unique act',ih rest']

theorem Captures.unique (h : Captures σ y color k es s t f)
    (h' : Captures σ y color k es s t g) : Matches f g := by
  obtain ⟨p,hp,hf⟩ := h
  obtain ⟨q,hq,hg⟩ := h'
  cases hp.determined hq
  exact hf.trans hg.symm

theorem Captures.transfer (h : Captures σ y color k es s t f) (e : Matches g f) :
    Captures σ y color k es s t g := by
  obtain ⟨p,hp,hf⟩ := h
  exact ⟨p,hp,e.trans hf⟩

theorem Captures.step (e : Event V) {p}
    (hp : Primitive σ y color e.move p)
    (he : Matches f (translate (surround (label σ y color) e
      (adjusted (label σ y color) k e.move p))))
    {q : b ⟶ c} (hq : Captures σ y color k es e.tgt t q) :
    Captures σ y color k (e :: es) e.src t (f ≫ q) := by
  obtain ⟨p',hp',h⟩ := hq
  refine ⟨_,.step e hp hp',?_⟩
  rw [Braiding.stack]
  exact he.stack h

theorem restrictEvents_cons (depth : V → ℤ) (P : Mask) (e : Event V) (es : List (Event V)) :
    restrictEvents depth P (e :: es) = if selected depth P e.move then
      (cut depth P e) :: restrictEvents depth P es else restrictEvents depth P es := by
  cases h : selected depth P e.move <;> simp [restrictEvents, h]

theorem selected_all (depth : V → ℤ) (m : Move V) : selected depth allDepths m = true := by
  cases m <;> rfl

theorem iso_of_translate {A B : Ends C} {p q : Tangle C A B}
    (h : translate p = translate q) : Isotopic p q := by
  have e := congrArg run h
  unfold translate at e
  rw [Frame.run_bring, Frame.run_bring] at e
  exact (depicted _ _).mp ((cancel_mono (arrange B).iso.inv).mp
    ((cancel_epi (arrange A).iso.hom).mp e))

end LeanK6.Divisibility.Layering
end

