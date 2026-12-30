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

public import LeanK6.LinkInvariants.BandMoves.Layout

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

abbrev Tick := unitInterval
abbrev clock (h k : ℝ) (i : Tick) := blend h k (i:ℝ)
abbrev vary (l r : Lineup C) (i : Tick) := mix (i:ℝ) l r

theorem clock_cont (h k : ℝ) : Continuous (clock h k) := cont_mix h k continuous_subtypeVal

variable {h' k' m' : ℝ}

def Transition (L R h k h' k' : ℝ) (l r f g : Lineup C) (P Q : Pattern C) : Prop :=
  ∃ W : Tick → Pattern C, Film
    (fun i => box L R (clock h h' i) (clock k k' i) (vary l f i) (vary r g i)) W ∧
    W 0 = P ∧ W 1 = Q

theorem Transition.merge {l' r' f' g' : Lineup C} {P' Q' : Pattern C}
    (u : Transition L R h m h' m' l r f g P Q)
    (v : Transition L R m k m' k' l' r' f' g' P' Q')
    (a : m ∈ Ioo h k) (b : m' ∈ Ioo h' k')
    (j : ∀ t : Tick, Mates (vary r g t) (vary l' f' t)) :
    Transition L R h k h' k' l r' f g' (P ⊔ P') (Q ⊔ Q') := by
  obtain ⟨A,d,p,q⟩ := u
  obtain ⟨B,e,w,z⟩ := v
  exact ⟨_,d.merge e (fun i => box_stack (blend_lt a.1 b.1 i.2)
    (blend_lt a.2 b.2 i.2) (j i)),by rw [p,w],by rw [q,z]⟩

theorem transition_wires (e : tags l = tags r) (u : tags l = tags f) (v : tags r = tags g)
    (a : h < k) (b : h' < k')
    (w : ∀ i : Tick, Safe L R (vary l f i) (vary r g i)) :
    Transition L R h k h' k' l r f g (wires h k l r) (wires h' k' f g) := by
  refine ⟨_,move_strip e u v (clock_cont ..) (clock_cont ..) continuous_subtypeVal
    (fun i => blend_lt a b i.2) w,?_,?_⟩
  · simp [clock,(mix_ends u).1,(mix_ends v).1]
  simp [clock,(mix_ends u).2,(mix_ends v).2]

theorem Lays.animate (p : Lays L R F h k l r P) (q : Lays L R F h' k' f g Q) :
    Transition L R h k h' k' l r f g P Q := by
  induction F generalizing h k h' k' l r f g P Q with
  | idle =>
    rw [Lays] at p q
    obtain ⟨a,i,j,rfl⟩ := p
    obtain ⟨b,u,v,rfl⟩ := q
    exact transition_wires (i.colors.trans j.colors.symm) (i.colors.trans u.colors.symm)
      (j.colors.trans v.colors.symm) a b (fun t => (i.mix_in u t.2).safe (j.mix_in v t.2))
  | play =>
    rw [Lays] at p q
    obtain ⟨i,j,m,x,y,a,d,rfl⟩ := p
    obtain ⟨u,v,m',x',y',b,e,rfl⟩ := q
    have w (t : Tick) := (d.move e t.2).safe (i.mix_in u t.2) (j.mix_in v t.2)
    exact Transition.merge
      (transition_wires (i.colors.trans d.colors.1.symm) (i.colors.trans u.colors.symm)
        (d.colors.1.trans e.colors.1.symm) a.1 b.1 (fun t => (w t).1))
      (transition_wires (d.colors.2.trans j.colors.symm) (d.colors.2.trans e.colors.2.symm)
        (j.colors.trans v.colors.symm) a.2 b.2 (fun t => (w t).2))
      a b (fun t => (d.move e t.2).mates)
  | seq _ _ ih ik =>
    rw [Lays] at p q
    obtain ⟨_,_,_,_,x,y,rfl⟩ := p
    obtain ⟨_,_,_,_,z,w,rfl⟩ := q
    exact (ih x z).merge (ik y w) ⟨x.height,y.height⟩ ⟨z.height,w.height⟩
      (fun t => (x.high.mix_in z.high t.2).order.matches)

theorem Lays.deform (p : Lays L R F h k l r P) (q : Lays L R F h k l r Q) :
    Deform (box L R h k l r) P Q := by
  obtain ⟨W,w,x,y⟩ := p.animate q
  simp only [clock,vary,mix_self,blend_self] at w
  exact w.deform x y

end LeanK6.Divisibility.Bands
end

