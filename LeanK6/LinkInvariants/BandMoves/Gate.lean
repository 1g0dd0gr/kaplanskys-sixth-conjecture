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

public import LeanK6.LinkInvariants.BandMoves.Pins

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Bands
open Strands LinkApprox Movies Set
open Braiding (Row strand cells)
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D I J : Type} {a b c d : Row C} {s t u v L R h k m x y z : ℝ}
   {p q w : E3}

variable {l r f g : Lineup C} {P Q : Pattern C} {i j : End C} {u v : Loc} {b₀ : Bool}

def inbox (u : Loc) : Lineup C → List (End C)
  | [] => []
  | (i,v)::l => if v = u then i::inbox u l else inbox u l

@[simp] theorem inbox_append (u : Loc) (l r : Lineup C) :
    inbox u (l ++ r) = inbox u l ++ inbox u r := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.cons_append,inbox,ih]; split <;>rfl

theorem mem_inbox : i ∈ inbox u l ↔ (i,u) ∈ l := by
  induction l with
  | nil => simp [inbox]
  | cons p l ih =>
    obtain ⟨j,v⟩ := p
    by_cases h : v = u
    · subst v; simp [inbox,ih]
    simp [inbox,ih,h,Ne.symm h]

theorem inbox_nil (a : ∀ p ∈ l, p.2 ≠ u) : inbox u l = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i f
  exact a _ (mem_inbox.mp f) rfl

theorem Within.vacant (d : Within L R l) (h : u.1 ∉ Ioo L R) : inbox u l = [] :=
  inbox_nil fun p w e => h (e ▸ d p w)

inductive Allowed (C : Type) : List (End C) → Prop
  | nil : Allowed C []
  | one (i : End C) : Allowed C [i]
  | fold (i : End C) : Allowed C [i,Movies.flip i]

def Ready (l : Lineup C) := ∀ u, Allowed C (inbox u l)

def gate (b : Bool) : List (End C) → Port C
  | [] => .blank
  | [i] => if i.2 = b then .source i.1 else .sink i.1
  | _::_::_ => .free

theorem Allowed.holds {l : List (End C)} (h : Allowed C l) (b : Bool) :
    (gate b l).holds (fun i => (i,b) ∈ l) (fun i => (i,!b) ∈ l) := by
  cases h with
  | nil => simp [gate,Port.holds]
  | one i => rcases i with ⟨d,_|_⟩ <;> cases b <;> simp [gate,Port.holds,eq_comm]
  | fold i => rcases i with ⟨d,_|_⟩ <;> cases b <;> simp [gate,Port.holds,Movies.flip]

theorem Allowed.distinct {l : List (End C)} (h : Allowed C l) :
    l.Pairwise (fun p q => p.2 ≠ q.2) := by
  cases h with
  | nil => exact .nil
  | one => simp
  | fold i => simp [Movies.flip]

theorem Ready.separates (h : Ready l) :
    l.Pairwise (fun a b => a.2 = b.2 → a.1.2 ≠ b.1.2) := by
  have aux (l : Lineup C) (u : Loc) (h : (inbox u l).Pairwise (fun p q => p.2 ≠ q.2)) :
      l.Pairwise (fun a b => a.2 = u → b.2 = u → a.1.2 ≠ b.1.2) := by
    induction l with
    | nil => exact .nil
    | cons p l ih =>
      rcases p with ⟨i,v⟩
      by_cases e : v = u
      · subst v
        simp only [inbox,ite_true,List.pairwise_cons] at h
        apply List.pairwise_cons.mpr
        refine ⟨fun ⟨j,w⟩ hj _ g => ?_,ih h.2⟩
        change w = u at g
        subst w
        exact h.1 j (mem_inbox.mpr hj)
      simp only [inbox,ite_eq_right e] at h
      exact List.pairwise_cons.mpr ⟨fun _ _ x => (e x).elim,ih h⟩
  rw [List.pairwise_iff_get]
  intro i j a e
  exact List.pairwise_iff_get.mp (aux l _ (h (l.get i).2).distinct) i j a rfl e.symm

end LeanK6.Divisibility.Bands
end

