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

public import LeanK6.LinkInvariants.HeightIntervals.Bare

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

theorem translated {a b a' b' : Ends C} {f : Tangle C a b} {g : Tangle C a' b'}
    (ha : a = a') (hb : b = b') (e : HEq f g) :
    Matches (translate f) (translate g) := by
  subst a' b'
  rw [eq_of_heq e]

private theorem twice_cast {X Y Z : Type} {e : X = Y} {d : Y = Z} {w : Z} :
    HEq (e.mpr (d.mpr w)) w := by subst X Y; rfl

theorem spin_at {c : C} {o : Bool} (hc : color i = c) (ho : up σ y i = o) (A : V → ℤ) :
    Matches (spin σ y color A i) (Turn.power c o (A i)) := by
  subst c o
  rfl

theorem compare_birth {c : C} {o : Bool}
    (hi : color i = c) (hj : color j = c)
    (ui : up σ y i = o) (uj : up σ y j = !o)
    {p} (h : Picture σ y color K [bare (.birth v i j)] [] [i,j] p) :
    Matches (translate p) (cup c o ≫ (Turn.power c o (K i) ⊚ Turn.power c (!o) (K j))) := by
  obtain ⟨_,_,f,hf,hp⟩ := on_step h
  cases hf with
  | cup _ _ _ _ hc ho =>
    rw [decoration] at hp
    apply hp.trans
    apply Matches.stack
    · subst c o
      apply translated (g:=.cup (color i) (up σ y i)) rfl
      · change (Ends.strand (color i) (up σ y i)).beside (.strand (color j) (up σ y j)) = _
        rw [← hc,ho]
      · unfold drawCup
        exact twice_cast
    change Matches (translate (.beside _ _)) _
    rw [beside]
    exact (spin_at hi ui _).pair (spin_at hj uj _)

theorem compare_death {c : C} {o : Bool}
    (hj : color j = c) (uj : up σ y j = o)
    {p} (h : Picture σ y color K [bare (.death v i j)] [i,j] [] p) :
    Matches (translate p) (cap c o) := by
  obtain ⟨_,_,f,hf,hp⟩ := on_step h
  cases hf with
  | cap _ _ _ _ hc ho =>
    apply hp.trans
    subst c o
    apply translated (g:=.cap (color j) (up σ y j)) _ rfl
    · unfold adjusted
      simp only [decorate,List.isEmpty_nil,↓reduceIte]
      unfold drawCap
      exact twice_cast
    change (Ends.strand (color i) (up σ y i)).beside (.strand (color j) (up σ y j)) = _
    rw [hc,ho]

theorem compare_pass {c : C} {o : Bool}
    (hi : color i = c) (ui : up σ y i = o)
    {p} (h : Picture σ y color K [bare (.pass v i j)] [i] [j] p) :
    Matches (translate p) (Turn.power c o (K j)) := by
  obtain ⟨_,_,f,hf,hp⟩ := on_step h
  cases hf with
  | straight _ _ _ _ hc ho =>
    rw [decoration] at hp
    apply hp.trans
    subst c o
    refine Matches.id_comp ?_ (spin_at hc.symm ho.symm K)
    rw [← show translate (Tangle.wires (.strand (color i) (up σ y i))) =
      𝟙 (strand (color i) (up σ y i)) from wires _]
    apply translated rfl
    · change Ends.strand (color j) (up σ y j) = _
      rw [← hc,← ho]
    unfold drawPass
    exact twice_cast

theorem reversed_birth {c : C} {o : Bool}
    (hi : color i = c) (hj : color j = c)
    (ui : up σ y i = o) (uj : up σ y j = !o)
    {p} (h : Picture σ y color K [bare (.birth v j i)] [] [j,i] p) :
    Matches (translate p) (Turn.birth c o ≫ (Turn.power c (!o) (K j) ⊚ Turn.power c o (K i))) := by
  cases o
  · exact compare_birth hj hi uj ui h
  exact compare_birth hj hi uj ui h

theorem reversed_death {c : C} {o : Bool}
    (hi : color i = c) (ui : up σ y i = !o)
    {p} (h : Picture σ y color K [bare (.death v j i)] [j,i] [] p) :
    Matches (translate p) (Turn.death c o) := by
  cases o
  · exact compare_death hi ui h
  exact compare_death hi ui h

end LeanK6.Divisibility.Slabs
end

