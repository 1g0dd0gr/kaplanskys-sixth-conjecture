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

public import LeanK6.LinkInvariants.ColoredTangles.Rebracket

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Tints
open LeanK6.Statements.Links Ends Tangle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6200
set_option synthInstance.maxSize 7000
variable {C D : Type} {π : C → D}
    {a b c d x y z u v w : Ends D} {A B E F X Y Z U V W : Ends C}

open LinkPosition
variable {I : Type} {σ : Equiv.Perm I} {ξ η ζ : I → ℝ} {col : I → D}
  {k : I → ℤ} {es : List (Event I)} {e : Event I} {m : Move I}
  {f : I → Ends D} {g h : I → Ends C} {l r t : List I}
  {α β γ : I → C}

theorem Tint.retype {p : Tangle D a b} {q : Tangle C A B} {u : Tangle D c d}
    {v : Tangle C X Y} (h : Tint π p q) (e₁ : a = c) (e₂ : b = d)
    (e₃ : A = X) (e₄ : B = Y) (hp : HEq p u) (hq : HEq q v) : Tint π u v := by
  subst c d X Y
  cases hp
  cases hq
  exact h

theorem Fixed.retype {p : Tangle D a b} {u : Tangle D c d} (h : Fixed π p)
    (e₁ : a = c) (e₂ : b = d) (hp : HEq p u) : Fixed π u := by
  subst c d
  cases hp
  exact h

theorem shift_heq {α β : Type} (e : α = β) (v : β) : HEq (e.mpr v) v := by cases e; rfl

theorem shift₂_heq {α β γ : Type} (e : α = β) (h : β = γ) (v : γ) :
    HEq (e.mpr (h.mpr v)) v := (shift_heq e _).trans (shift_heq h v)

def wrapped (f : I → Ends D) (e : Event I)
    (p : Tangle D (block f e.move.src) (block f e.move.tgt)) :
    Tangle D (row f (e.left ++ (e.move.src ++ e.right)))
      (row f (e.left ++ (e.move.tgt ++ e.right))) :=
  besideLeft f (separate f e.right e.move.src ≫
    (p ⊠ wires (row f e.right) ≫ combine f e.right e.move.tgt)) e.left

theorem surround_eq (f : I → Ends D) (e : Event I)
    (p : Tangle D (block f e.move.src) (block f e.move.tgt)) :
    HEq (surround f e p) (wrapped f e p) := by
  unfold surround wrapped
  simp only [id_eq]
  apply shift₂_heq

theorem Tint.wrap {p : Tangle D (block f e.move.src) (block f e.move.tgt)}
    {q : Tangle C (block g e.move.src) (block g e.move.tgt)}
    (v : Tint π p q) (u : ∀ i, Label π (f i) (g i)) :
    Tint π (surround f e p) (surround g e q) := by
  have k (r) : Labels π f g r := fun i _ => u i
  have h : Tint π (wrapped f e p) (wrapped g e q) :=
    .atLeft (.stack ((k _).sep (k _))
      (.stack (.beside v (.wires (k _).onRow)) ((k _).comb (k _)))) (k _)
  exact h.retype (by simp [Event.src]) (by simp [Event.tgt]) (by simp [Event.src])
    (by simp [Event.tgt]) (surround_eq ..).symm (surround_eq ..).symm

theorem Fixed.wrap {p : Tangle D (block f e.move.src) (block f e.move.tgt)}
    (u : Fixed π p) : Fixed π (surround f e p) := by
  have h : Fixed π (wrapped f e p) :=
    Fixed.atLeft (Fixed.initial (sep_forward _ _ _ _)
      (Fixed.final (Fixed.beside u (Forward.fixed (Forward.wires _ _)))
        (comb_backward _ _ _ _))) _
  intro A B s t x y
  exact Fixed.retype h (by simp [Event.src]) (by simp [Event.tgt]) (surround_eq ..).symm x y

def Inner (π : C → D) {s t : List I} (g h : I → Ends C)
    (p : Tangle D (block f s) (block f t)) : Prop :=
  ∃ w : Tangle C (block g s) (block h t), Tint π p w

theorem peel_wrap {p : Tangle D (block f e.move.src) (block f e.move.tgt)}
    {q : Tangle C A B} (u : Tint π (surround f e p) q)
    (a : A = row g e.src) (b : B = row h e.tgt) :
    (∀ i ∈ e.left, g i = h i) ∧ (∀ i ∈ e.right, g i = h i) ∧
      Inner (f:=f) (s:=e.move.src) (t:=e.move.tgt) π g h p := by
  simp only [Event.src,Event.tgt,List.append_assoc] at a b
  subst A B
  have k := u.retype (by simp [Event.src]) (by simp [Event.tgt]) rfl rfl
    (surround_eq f e p) (HEq.refl q)
  unfold wrapped at k
  obtain ⟨l,_,j⟩ := peel_left k
  exact ⟨l,peel_middle j⟩

end LeanK6.Divisibility.Tints
end

