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

public import LeanK6.LinkInvariants.BandMoves.Gate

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

inductive MatchAt (C : Type) : List (End C) → List (End C) → Prop
  | none : MatchAt C [] []
  | pass (i : End C) : MatchAt C [i] [i]
  | cup (i : End C) : MatchAt C [] [i,Movies.flip i]
  | cap (i : End C) : MatchAt C [Movies.flip i,i] []

def Mates (l r : Lineup C) := ∀ u, MatchAt C (inbox u l) (inbox u r)

theorem MatchAt.fits {a b : List (End C)} (h : MatchAt C a b) :
    Port.Fits (gate false a) (gate true b) .free := by
  cases h with
  | none => exact .left .enlarge
  | pass i =>
    rcases i with ⟨d,_|_⟩
    · exact .direct d
    exact .reverse d
  | cup => exact .right (.same _)
  | cap => exact .left (.same _)

theorem Mates.ready (h : Mates l r) : Ready l ∧ Ready r := by
  suffices ∀ u, Allowed C (inbox u l) ∧ Allowed C (inbox u r) from
    ⟨fun u => (this u).1,fun u => (this u).2⟩
  intro u
  have k := h u
  generalize inbox u l = a at k ⊢
  generalize inbox u r = b at k ⊢
  cases k with
  | none => exact ⟨.nil,.nil⟩
  | pass i => exact ⟨.one _,.one _⟩
  | cup i => exact ⟨.nil,.fold _⟩
  | cap i =>
    rcases i with ⟨d,_|_⟩
    · exact ⟨.fold (d,true),.nil⟩
    exact ⟨.fold (d,false),.nil⟩

theorem Rising.matches (d : Rising l) : Mates l l := by
  intro u
  induction l with
  | nil => exact .none
  | cons p l ih =>
    obtain ⟨j,v⟩ := p
    obtain ⟨a,b⟩ := List.pairwise_cons.mp d
    by_cases h : v = u
    · subst v
      have z := inbox_nil (l:=l) (u:=u) (fun p w e => (a p w).ne (congrArg Prod.fst e.symm))
      simp only [inbox,ite_true,z]
      exact .pass j
    simp only [inbox,ite_eq_right h]
    exact ih b

theorem Rising.ready (d : Rising l) : Ready l := d.matches.ready.1

theorem Mates.append (a : Mates l r) (b : Mates f g)
    (i : ∀ p ∈ l ++ r, ∀ q ∈ f ++ g, p.2 ≠ q.2) : Mates (l ++ f) (r ++ g) := by
  intro u
  rw [inbox_append,inbox_append]
  by_cases h : ∃ p ∈ l ++ r, p.2 = u
  · obtain ⟨p,hp,rfl⟩ := h
    rw [inbox_nil (l:=f) (fun q k => Ne.symm (i p hp q (List.mem_append_left _ k))),
      inbox_nil (l:=g) (fun q k => Ne.symm (i p hp q (List.mem_append_right _ k))),
      List.append_nil,List.append_nil]
    exact a _
  push Not at h
  rw [inbox_nil (l:=l) (fun p hp => h p (List.mem_append_left _ hp)),
    inbox_nil (l:=r) (fun p hp => h p (List.mem_append_right _ hp))]
  exact b _

def box (L R h k : ℝ) (l r : Lineup C) : Site C := fun p =>
  if p 0 ∈ Ioo L R then
    if p 1 = h then gate true (inbox (spot p) l) else
    if p 1 = k then gate false (inbox (spot p) r) else
    if p 1 ∈ Ioo h k then .free else .blank
  else .blank

theorem box_stack (a : h < m) (b : m < k) (e : Mates r f) :
    Fits (box L R h m l r) (box L R m k f g) (box L R h k l g) := by
  intro p
  by_cases x : p 0 ∈ Ioo L R
  · by_cases y : p 1 = m
    · simp only [box,ite_eq_left x,y,ite_true,ite_eq_right a.ne',ite_eq_right b.ne,
        ite_eq_left (show m ∈ Ioo h k from ⟨a,b⟩)]
      exact (e _).fits
    rcases lt_or_gt_of_ne y with t|t
    · have w : p 1 ∈ Ioo h m ↔ p 1 ∈ Ioo h k := by simp [t,t.trans b]
      simp only [box,ite_eq_left x,ite_eq_right y,ite_eq_right (t.trans b).ne,
        w,ite_eq_right (show p 1 ∉ Ioo m k from fun q => t.not_ge q.1.le)]
      exact .left (.same _)
    have w : p 1 ∈ Ioo m k ↔ p 1 ∈ Ioo h k := by simp [t,a.trans t]
    simp only [box,ite_eq_left x,ite_eq_right y,ite_eq_right (a.trans t).ne',
      w,ite_eq_right (show p 1 ∉ Ioo h m from fun q => t.not_ge q.2.le)]
    exact .right (.same _)
  simp only [box,ite_eq_right x]
  exact .left (.same _)

end LeanK6.Divisibility.Bands
end

