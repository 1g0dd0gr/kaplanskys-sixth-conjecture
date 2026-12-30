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
public import LeanK6.LinkInvariants.HeightOrdering.Comparison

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

variable {V : Type*} {σ : Equiv.Perm V} {x y z : V → ℝ} {color : V → C} {k depth : V → ℤ}
  {es fs : List (Event V)} {s t : List V} {log : List (V × Bool)}

inductive BySwaps (R : V → V → Prop) : List V → List V → Prop where
  | refl (s : List V) : BySwaps R s s
  | single (l r : List V) {i j : V} (h : R i j) :
      BySwaps R (l ++ i :: j :: r) (l ++ j :: i :: r)
  | trans {s t u} (h : BySwaps R s t) (k : BySwaps R t u) : BySwaps R s u

namespace BySwaps
variable {R : V → V → Prop}

theorem across {i : V} (a l r : List V) (h : ∀ j ∈ l, R i j) :
    BySwaps R (a ++ i :: (l ++ r)) (a ++ (l ++ i :: r)) := by
  induction l generalizing a with
  | nil => exact .refl _
  | cons j l ih =>
    have k := ih (a ++ [j]) (fun m hm => h m (List.mem_cons_of_mem _ hm))
    rw [List.append_assoc, List.append_assoc a [j]] at k
    exact (single a (l ++ r) (h j (List.mem_cons_self ..))).trans k

theorem withPrefix (p : s.Perm t)
    (h : ∀ i j, [i,j].Sublist s → [j,i].Sublist t → R i j) (a : List V) :
    BySwaps R (a ++ s) (a ++ t) := by
  induction s generalizing a t with
  | nil =>
    have he : t = [] := p.symm.eq_nil
    subst t
    exact .refl _
  | cons i s ih =>
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (p.mem_iff.mp (List.mem_cons_self : i ∈ i :: s))
    have perm : s.Perm (l ++ r) := (p.trans List.perm_middle).cons_inv
    have sub : (l ++ r).Sublist (l ++ i :: r) :=
      (List.sublist_cons_of_sublist i (List.Sublist.refl r)).append_left _
    have k := ih perm (fun j m hj hm =>
      h j m (List.sublist_cons_of_sublist i hj) (hm.trans sub)) (a ++ [i])
    rw [List.append_assoc, List.append_assoc a [i]] at k
    refine k.trans (across a l r ?_)
    intro j hj
    have hj' := perm.mem_iff.mpr (List.mem_append_left r hj)
    exact h i j ((List.singleton_sublist.mpr hj').cons_cons i)
      ((List.singleton_sublist.mpr hj).append (List.singleton_sublist.mpr (List.mem_cons_self : i ∈ i :: r)))

theorem of_inversions (p : s.Perm t)
    (h : ∀ i j, [i,j].Sublist s → [j,i].Sublist t → R i j) :
    BySwaps R s t :=
  withPrefix p h []

end BySwaps

variable {R : (V → ℤ) → Prop} {depth' : V → ℤ}

def Common (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C) (R : (V → ℤ) → Prop)
    (s t : List V) : Prop :=
  ∃ p, ∀ d, R d → Swaps σ y color d s t p

def Allowed (R : (V → ℤ) → Prop) (i j : V) : Prop :=
  ∃ b, ∀ d, R d → Exchange d (.cross i j b)

namespace Common

theorem refl (s : List V) : Common σ y color R s s := ⟨_,fun _ _ => .wires _⟩

theorem trans {u : List V} (h : Common σ y color R s t) (k : Common σ y color R t u) :
    Common σ y color R s u := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨_,fun d hd => (hp d hd).stack (hq d hd)⟩

theorem swap (l r : List V) {i j : V} (h : Allowed R i j) :
    Common σ y color R (l ++ i :: j :: r) (l ++ j :: i :: r) := by
  obtain ⟨b,h⟩ := h
  let e : Event V := ⟨0,l,r,.cross i j b⟩
  have hp : ∃ p, Primitive σ y color e.move p := by
    dsimp only [e]
    cases b
    · exact ⟨_,.under _ _⟩
    · exact ⟨_,.over _ _⟩
  obtain ⟨p,hp⟩ := hp
  have hs : e.src = l ++ i :: j :: r := List.append_assoc l [i,j] r
  have ht : e.tgt = l ++ j :: i :: r := List.append_assoc l [j,i] r
  rw [← hs, ← ht]
  exact ⟨_,fun d hd => .single e hp (h d hd)⟩

theorem build (h : BySwaps (Allowed R) s t) : Common σ y color R s t := by
  induction h with
  | refl => exact .refl _
  | single l r h => exact swap l r h
  | trans _ _ ih ik => exact ih.trans ik

theorem across {i : V} (a l r : List V) (h : ∀ j ∈ l, Allowed R i j) :
    Common σ y color R (a ++ i :: (l ++ r)) (a ++ (l ++ i :: r)) :=
  build (BySwaps.across a l r h)

theorem withPrefix (p : s.Perm t)
    (h : ∀ i j, [i,j].Sublist s → [j,i].Sublist t → Allowed R i j) (a : List V) :
    Common σ y color R (a ++ s) (a ++ t) :=
  build (BySwaps.withPrefix p h a)

theorem of_inversions (p : s.Perm t)
    (h : ∀ i j, [i,j].Sublist s → [j,i].Sublist t → Allowed R i j) :
    Common σ y color R s t :=
  withPrefix p h []

end Common

theorem simultaneous_swaps (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C)
    (p : s.Perm t)
    (h : ∀ i j, [i,j].Sublist s → [j,i].Sublist t →
      depth i ≠ depth j ∧ depth' i ≠ depth' j ∧ (depth i > depth j ↔ depth' i > depth' j)) :
    ∃ q, Swaps σ y color depth s t q ∧ Swaps σ y color depth' s t q := by
  have a : Common σ y color (fun d => d = depth ∨ d = depth') s t := by
    apply Common.of_inversions p
    intro i j hs ht
    obtain ⟨hi,hj,hij⟩ := h i j hs ht
    refine ⟨decide (depth i > depth j), ?_⟩
    rintro d (rfl|rfl)
    · exact ⟨hi,by simp⟩
    · exact ⟨hj,by simpa using hij⟩
  obtain ⟨q,hq⟩ := a
  exact ⟨q,hq _ (.inl rfl),hq _ (.inr rfl)⟩

open LinkPosition (Slice Active LeftOf)

theorem simultaneous_slices {X Y U W : V → ℝ} {a b : ℝ}
    (y : V → ℝ) (color : V → C)
    (hs : Slice σ X Y a s) (ht : Slice σ U W b t)
    (same : ∀ i, Active σ Y i a ↔ Active σ W i b)
    (h : ∀ i j, Active σ Y i a → Active σ Y j a →
      LeftOf σ X Y a i j → LeftOf σ U W b j i →
      depth i ≠ depth j ∧ depth' i ≠ depth' j ∧ (depth i > depth j ↔ depth' i > depth' j)) :
    ∃ q, Swaps σ y color depth s t q ∧ Swaps σ y color depth' s t q := by
  apply simultaneous_swaps
  · exact (List.perm_ext_iff_of_nodup hs.nodup ht.nodup).mpr fun i =>
      (hs.mem i).trans ((same i).trans (ht.mem i).symm)
  intro i j p q
  exact h i j ((hs.mem i).mp (p.subset (by simp))) ((hs.mem j).mp (p.subset (by simp)))
    ((List.pairwise_cons.mp (hs.sorted.sublist p)).1 j (by simp))
    ((List.pairwise_cons.mp (ht.sorted.sublist q)).1 i (by simp))

end LeanK6.Divisibility.Layering
end

