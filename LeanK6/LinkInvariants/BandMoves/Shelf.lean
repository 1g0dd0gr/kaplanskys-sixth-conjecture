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

public import LeanK6.LinkInvariants.BandMoves.Distant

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

variable {F : Raw C a b} {G : Raw C b c} {e : Step C a b}

def Distinct (l : Lineup C) := l.Pairwise (fun p q => p.2 ≠ q.2)

theorem Distinct.mates (d : Distinct l) : Mates l l := by
  intro u
  induction l with
  | nil => exact .none
  | cons p l ih =>
    obtain ⟨j,v⟩ := p
    obtain ⟨a,b⟩ := List.pairwise_cons.mp d
    by_cases h : v = u
    · subst v
      have z := inbox_nil (l:=l) (u:=u) (fun p w => Ne.symm (a p w))
      simp only [inbox,ite_true,z]
      exact .pass j
    simp only [inbox,ite_eq_right h]
    exact ih b

theorem Distinct.inbox_eq (d : Distinct l) (e : l.Perm r) (u : Loc) :
    inbox u l = inbox u r := by
  have q := d.mates u
  have a : (inbox u l).Perm (inbox u r) := by
    have h (l : Lineup C) : inbox u l = (l.filter fun p => decide (p.2 = u)).map Prod.fst := by
      induction l with
      | nil => rfl
      | cons p l ih =>
        obtain ⟨i,v⟩ := p
        by_cases x : v = u <;> simp [inbox,x,ih]
    rw [h,h]
    exact (e.filter _).map _
  generalize inbox u l = t at a q ⊢
  cases q
  · exact List.Perm.nil_eq a
  simpa using a

theorem perm_box {x y : Lineup C} (d : Distinct l) (f : Distinct r)
    (i : l.Perm x) (j : r.Perm y) : box L R h k l r = box L R h k x y := by
  funext p
  simp only [box,d.inbox_eq i _,f.inbox_eq j _]

def profile (l : Lineup C) : List (End C × ℝ) := l.map (fun p => (p.1,p.2.2))

structure Shelf (L R : ℝ) (d : List (End C × ℝ)) (l : Lineup C) : Prop where
  set : profile l = d
  space : Within L R l
  rank : d.Pairwise (fun i j => i.2 ≠ j.2)

variable {code : List (End C × ℝ)}

theorem Shelf.colors (i : Shelf L R code l) : tags l = code.map Prod.fst := by
  rw [← i.set,profile,List.map_map];rfl

theorem Shelf.distinct (i : Shelf L R code l) : Distinct l := by
  have e := i.rank
  rw [← i.set,profile,List.pairwise_map] at e
  exact e.imp (fun j h => j (congrArg (@Prod.snd ℝ ℝ) h))

theorem profile_mix (p : profile l = profile r) (s : ℝ) : profile (mix s l r) = profile l := by
  induction l generalizing r with
  | nil => cases r <;>rfl
  | cons a l ih =>
    cases r with
    | nil => simp [profile] at p
    | cons b r =>
      obtain ⟨w,h⟩ := List.cons.inj p
      have k : a.2.2 = b.2.2 := congrArg (@Prod.snd (End C) ℝ) w
      change (a.1,blend a.2.2 b.2.2 s) :: profile (mix s l r) = (a.1,a.2.2) :: profile l
      rw [ih h,← k,blend_self]

theorem Shelf.mix_in (i : Shelf L R code l) (j : Shelf L R code r) (w : s ∈ Icc (0:ℝ) 1) :
    Shelf L R code (mix s l r) :=
  ⟨(profile_mix (i.set.trans j.set.symm) _).trans i.set,
    i.space.mix_in j.space (i.colors.trans j.colors.symm) w,i.rank⟩

theorem Shelf.safe (i : Shelf L R code l) (j : Shelf L R code r) : Safe L R l r :=
  ⟨i.colors.trans j.colors.symm,i.space,j.space,i.distinct.mates.ready.1,j.distinct.mates.ready.1,
   fun _ w => (i.mix_in j (Ioo_subset_Icc_self w)).distinct⟩

end LeanK6.Divisibility.Bands
end

