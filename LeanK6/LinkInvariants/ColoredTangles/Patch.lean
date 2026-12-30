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

public import LeanK6.LinkInvariants.ColoredTangles.Adjust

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

def Uses (e : Event I) (i : I) := i ∈ e.src ∨ i ∈ e.tgt

def SameOn (es : List (Event I)) (α β : I → C) := ∀ e ∈ es, ∀ i, Uses e i → α i = β i

def Fits (σ : Equiv.Perm I) (π : C → D) (col : I → D) (α : I → C) (e : Event I) :=
  (∀ i, Uses e i → π (α i) = col i) ∧ ∀ v, e.move.vertex = some v → α (σ.symm v) = α v

def patch (e : Event I) (α β : I → C) (i : I) : C := if i ∈ e.src then α i else β i

theorem fit_event {p} {q : Tangle C A B}
    (v : Valid σ ξ η ζ e) (s : NoShort σ) (u : Primitive σ η col e.move p)
    (w : Tint π (surround (label σ η col) e (adjusted (label σ η col) k e.move p)) q)
    (a : A = row (label σ η α) e.src) (b : B = row (label σ η β) e.tgt) :
    (∀ i ∈ e.tgt, patch e α β i = β i) ∧
    ∀ γ : I → C, (∀ i, Uses e i → γ i = patch e α β i) → Fits σ π col γ e := by
  obtain ⟨l,r,m⟩ := peel_wrap w a b
  have t := follows_primitive u (adjusted_inv m)
  have x (i : I) (h : i ∈ e.src) : patch e α β i = α i := ite_eq_left h
  have y (i : I) (h : i ∈ e.tgt) : patch e α β i = β i := by
    by_cases d : i ∈ e.src
    · rw [x i d]
      by_cases f : i ∈ e.left
      · exact label_eq (l _ f)
      by_cases g : i ∈ e.right
      · exact label_eq (r _ g)
      simp only [Event.src,Event.tgt,List.mem_append,f,g,false_or,or_false] at d h
      exact t.agree v.action s d h
    exact ite_eq_right d
  refine ⟨y,?_⟩
  intro γ j
  have i₁ (i : I) (h : i ∈ e.src) : γ i = α i := (j i (.inl h)).trans (x i h)
  have i₂ (i : I) (h : i ∈ e.tgt) : γ i = β i := (j i (.inr h)).trans (y i h)
  constructor
  · intro i h
    obtain ⟨z,k⟩ := w.ends
    rw [a] at z
    rw [b] at k
    rcases h with d|d
    · rw [i₁ i d]; exact label_refines (Labels.of_row z i d)
    rw [i₂ i d]; exact label_refines (Labels.of_row k i d)
  exact fun _ d => t.atVertex v.action
    (fun i h => i₁ i (by simp [Event.src,h])) (fun i h => i₂ i (by simp [Event.tgt,h])) d

variable [Finite I]

theorem before_nodup (v : Valid σ ξ η ζ e) (r : Regular ξ η) (s : NoShort σ) :
    e.src.Nodup := by
  obtain ⟨h,d,u⟩ := clear_before r s e.height
  exact (v.before h d u).nodup

theorem survives {e' : Event I} (v : Valid σ ξ η ζ e) (w : Valid σ ξ η ζ e')
    (r : Regular ξ η) (s : NoShort σ) (lt : e.height < e'.height)
    {i : I} (a : i ∈ e.src) (b : Uses e' i) : i ∈ e.tgt := by
  obtain ⟨h,d,u⟩ := clear_before r s e.height
  obtain ⟨k,m,t⟩ := clear_after r s e.height
  obtain ⟨h',d',u'⟩ := clear_before r s e'.height
  obtain ⟨k',m',t'⟩ := clear_after r s e'.height
  rw [(v.before h d u).mem,u.before d] at a
  rw [(v.after k m t).mem,t.after m]
  refine ⟨.inl a.1,?_⟩
  have l : Above σ η i e'.height ∨ EndAt σ η i e'.height := by
    rcases b with b|b
    · rw [(w.before h' d' u').mem,u'.before d'] at b; exact b.2
    rw [(w.after k' m' t').mem,t'.after m'] at b; exact .inl b.2
  rcases l with (x|x)|(x|x)
  · exact .inl (lt.trans x)
  · exact .inr (lt.trans x)
  · exact .inl (lt.trans_eq x.symm)
  exact .inr (lt.trans_eq x.symm)

theorem patch_later (v : Valid σ ξ η ζ e) (r : Regular ξ η) (s : NoShort σ)
    (w : ∀ f ∈ es, Valid σ ξ η ζ f) (lt : ∀ f ∈ es, e.height < f.height)
    (b : ∀ i ∈ e.tgt, patch e α β i = β i)
    (u : SameOn (e :: es) γ (patch e α β)) : SameOn es γ β := by
  intro f hf i hi
  rw [u f (.tail _ hf) i hi]
  by_cases a : i ∈ e.src
  · exact b i (survives v (w f hf) r s (lt f hf) a hi)
  exact ite_eq_right a

end LeanK6.Divisibility.Tints
end

