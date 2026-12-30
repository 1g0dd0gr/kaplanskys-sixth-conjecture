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

public import LeanK6.LinkInvariants.BandMoves.Straight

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

abbrev fork (i j k : End C) (z a b c : ℝ) : Lineup C :=
  [(i,a,z),(j,b,z),(k,c,0)]

abbrev singletonRow (j : End C) (x : ℝ) : Lineup C := [(j,x,0)]

def Fork (i j k : End C) (z : ℝ) (l : Lineup C) : Prop :=
  ∃ a b c, l = fork i j k z a b c ∧ a < b

def Apex (i j k : End C) (z : ℝ) (l : Lineup C) : Prop :=
  ∃ a c, l = fork i j k z a a c

variable {o : End C} {x' y' z' : ℝ}

theorem blend_level (a b z s : ℝ) :
    blend (a,z) (b,z) s = (blend a b s,z) := Prod.ext rfl (blend_self z s)

theorem Fork.move (p : Fork i j o z l) (q : Fork i j o z r) (w : s ∈ Icc (0:ℝ) 1) :
    Fork i j o z (mix s l r) := by
  obtain ⟨a,b,c,rfl,u⟩ := p
  obtain ⟨x,y,t,rfl,v⟩ := q
  exact ⟨blend a x s,blend b y s,blend c t s,by simp [fork,blend_level],blend_lt u v w⟩

theorem Apex.move (p : Apex i j o z l) (q : Apex i j o z r) (s : ℝ) :
    Apex i j o z (mix s l r) := by
  obtain ⟨a,c,rfl⟩ := p
  obtain ⟨x,y,rfl⟩ := q
  exact ⟨blend a x s,blend c y s,by simp [fork,blend_level]⟩

theorem Fork.after (p : Fork i j o z l) (q : Apex i j o z r) (w : s ∈ Ioo (0:ℝ) 1) :
    Fork i j o z (mix s r l) ∧ Fork i j o z (mix s l r) := by
  obtain ⟨a,b,c,rfl,u⟩ := p
  obtain ⟨x,y,rfl⟩ := q
  exact ⟨⟨blend x a s,blend x b s,blend y c s,by simp [fork,blend_level],
    add_lt_add_right (mul_lt_mul_of_pos_left u w.1) _⟩,
    ⟨blend a x s,blend b x s,blend c y s,by simp [fork,blend_level],
      add_lt_add_left (mul_lt_mul_of_pos_left u (sub_pos.mpr w.2)) _⟩⟩

theorem Fork.distinct (p : Fork i j o z l) (n : z ≠ 0) : Distinct l := by
  obtain ⟨a,b,c,rfl,u⟩ := p
  simp [Distinct,fork,n,u.ne]

theorem fork_distinct (i j o : End C) {a b : ℝ} (c : ℝ) (n : z ≠ 0) (w : a < b) :
    Distinct (fork i j o z a b c) :=
  Fork.distinct ⟨_,_,_,rfl,w⟩ n

theorem cup_mates (i o : End C) (n : z ≠ 0) (a b : ℝ) :
    Mates (singletonRow o b) (fork i (Movies.flip i) o z a a b) := by
  intro u
  by_cases h : (a,z) = u
  · have v : (b,(0:ℝ)) ≠ u := fun e => n (congrArg Prod.snd (h.trans e.symm))
    simp only [inbox,ite_eq_left h,ite_eq_right v]
    exact .cup i
  simp only [inbox,ite_eq_right h]
  split
  · exact .pass o
  exact .none

theorem cap_mates (i o : End C) (n : z ≠ 0) (a b : ℝ) :
    Mates (fork (Movies.flip i) i o z a a b) (singletonRow o b) := by
  intro u
  by_cases h : (a,z) = u
  · have v : (b,(0:ℝ)) ≠ u := fun e => n (congrArg Prod.snd (h.trans e.symm))
    simp only [inbox,ite_eq_left h,ite_eq_right v]
    exact .cap i
  simp only [inbox,ite_eq_right h]
  split
  · exact .pass o
  exact .none

end LeanK6.Divisibility.Bands
end

