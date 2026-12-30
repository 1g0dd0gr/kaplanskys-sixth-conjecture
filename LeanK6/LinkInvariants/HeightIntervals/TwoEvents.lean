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

public import LeanK6.LinkInvariants.HeightIntervals.PivotMove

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

variable {es fs : List (Event V)} {e f : Event V}

def prior (es : List (Event V)) (a : ℝ) := es.filter fun e => decide (e.height < a)
def later (es : List (Event V)) (b : ℝ) := es.filter fun e => decide (b < e.height)

theorem prior_mem : e ∈ prior es a ↔ e ∈ es ∧ e.height < a := by
  simp [prior]

theorem later_mem : e ∈ later es b ↔ e ∈ es ∧ b < e.height := by
  simp [later]

theorem two_events [Finite V] (T : Trace σ x y z es) (r : Regular x y) (s : NoShort σ)
    (u : Valid σ x y z e) (w : Valid σ x y z f)
    (m : e.height = a) (n : f.height = b) (ab : a < b)
    (h : ∀ t, a ≤ t → t ≤ b → Critical σ x y t → t = a ∨ t = b) :
    es = prior es a ++ [e,f] ++ later es b := by
  subst a b
  have ef := T.mem_of_valid r s u
  have fe := T.mem_of_valid r s w
  have p : (prior es e.height ++ [e,f] ++ later es f.height).Pairwise
      (fun e f => e.height < f.height) := by
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨T.increasing.filter _,
      by simp [ab],?_⟩,T.increasing.filter _,?_⟩
    · intro i hi j hj
      have l := (prior_mem.mp hi).2
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl
      · exact l
      exact l.trans ab
    intro i hi j hj
    have r := (later_mem.mp hj).2
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with g|rfl|rfl
    · exact (prior_mem.mp g).2.trans (ab.trans r)
    · exact ab.trans r
    exact r
  have nd := p.imp (S:=(· ≠ ·)) fun h e => h.ne (congrArg Event.height e)
  apply List.Perm.eq_of_pairwise _ T.increasing p
  · apply (List.perm_ext_iff_of_nodup T.nodup nd).mpr
    intro i
    simp only [List.mem_append,prior_mem,later_mem,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · intro a
      by_cases b : i.height < e.height
      · exact .inl (.inl ⟨a,b⟩)
      by_cases c : f.height < i.height
      · exact .inr ⟨a,c⟩
      exact .inl (.inr ((h _ (not_lt.mp b) (not_lt.mp c) (T.sound _ a).critical).imp
        (T.eq_of_height_eq a ef) (T.eq_of_height_eq a fe)))
    rintro ((g|rfl|rfl)|g)
    · exact g.1
    · exact ef
    · exact fe
    exact g.1
  exact fun _ _ _ _ i j => (lt_asymm i j).elim

def forward (v i j : V) (L R : List V) (l r : Bool) (a b : ℝ) : List (Event V) :=
  [nearEvent v i j L R l true r a,farEvent v i j L R l true r b]

def backward (v i j : V) (L R : List V) (l r : Bool) (a b : ℝ) : List (Event V) :=
  [farEvent v i j L R l false r a,nearEvent v i j L R l false r b]

def Avoids (v : V) (es : List (Event V)) :=
  ∀ e ∈ es, v ∉ e.src ∧ v ∉ e.tgt

variable {X' Y' Z' : V → ℝ} [Finite V] {L R : List V}

theorem paired_traces
    (w : Sides σ x y v L R) (p : NearLane σ v x y X Y) (q : NearLane σ v x y X' Y')
    (e : Paired σ v X Y Z X' Y' Z') (pos : Y v < Y (σ v))
    (T : Trace σ X Y Z es) (U : Trace σ X' Y' Z' fs) :
    ∃ start finish, Avoids v start ∧ Avoids v finish ∧
      es = start ++ forward v (σ.symm v) (σ v) L R
        (up σ y (σ.symm v)) (up σ y (σ v)) (Y v) (Y (σ v)) ++ finish ∧
      fs = start ++ backward v (σ.symm v) (σ v) L R
        (up σ y (σ.symm v)) (up σ y (σ v)) (Y v) (Y (σ v)) ++ finish := by
  have l : ∀ t, t < Y v → Outside σ Y v t := fun _ h => .inl ⟨h,h.trans pos⟩
  have r : ∀ t, Y (σ v) < t → Outside σ Y v t := fun _ h => .inr ⟨pos.trans h,h⟩
  refine ⟨prior es (Y v),later es (Y (σ v)),?_,?_,?_,?_⟩
  · intro g a
    exact (e.valid (l _ (prior_mem.mp a).2) (T.sound _ (prior_mem.mp a).1)).2
  · intro g a
    exact (e.valid (r _ (later_mem.mp a).2) (T.sound _ (later_mem.mp a).1)).2
  · have g := p.near_valid w Z
    have h := p.far_valid w Z
    rw [show up σ Y v = true from decide_eq_true pos] at g h
    apply two_events T e.first e.short g h rfl rfl pos
    intro t a b
    exact p.critical fun j => j.elim (fun h => a.not_gt h.1) (fun h => b.not_gt h.2)
  have g := q.near_valid w Z'
  have h := q.far_valid w Z'
  have a : Y' v = Y (σ v) := by rw [e.swap,exchange_start]
  have b : Y' (σ v) = Y v := by rw [e.swap,exchange_end]
  rw [show up σ Y' v = false from decide_eq_false (by rw [a,b]; exact pos.not_gt),a] at g
  rw [show up σ Y' v = false from decide_eq_false (by rw [a,b]; exact pos.not_gt),b] at h
  rw [show prior es (Y v) = prior fs (Y v) from e.common T U _ l,
      show later es (Y (σ v)) = later fs (Y (σ v)) from e.common T U _ r]
  apply two_events U e.second e.short h g rfl rfl pos
  intro t u v c
  have d := q.critical (t:=t) (by
    rw [Outside,a,b]
    exact fun j => j.elim (fun h => u.not_gt h.2) (fun h => v.not_gt h.1)) c
  rwa [a,b,or_comm] at d

end LeanK6.Divisibility.Slabs
end

