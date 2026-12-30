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

public import LeanK6.LinkInvariants.BandMoves.Shrink
public import LeanK6.LinkInvariants.BandMoves.Room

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

variable {P Q : Pattern C} {i j : End C} {u v : Loc} {r : E3}

theorem zone_fills {l r : Lineup C} (a : box (-3) 3 0 4 l r p = gate true [i])
    (b : box (-3) 3 0 4 l r q = gate false [i])
    (c : ∀ y ∈ l, lift 0 y.2 = p ∨ lift 0 y.2 = q)
    (d : ∀ y ∈ r, lift 4 y.2 = p ∨ lift 4 y.2 = q) :
    Fills (zone i p q) (box (-3) 3 0 4 l r) := by
  intro x
  by_cases e : x = p
  · rw [e,zone,ite_eq_left rfl,a]
    exact .same _
  by_cases f : x = q
  · rw [zone,ite_eq_right e,ite_eq_left f,f,b]
    exact .same _
  simp only [zone,ite_eq_right e,ite_eq_right f]
  by_cases w : Inner x
  · have y := w.2
    simp only [box,ite_eq_left w.1,ite_eq_right y.1.ne',ite_eq_right y.2.ne,
      ite_eq_left y]
    split_ifs
    · exact .same _
    exact .enlarge
  rw [ite_eq_right (show ¬(Inner x ∧ x 2 ∈ Ioo (p 2) (q 2)) from mt And.left w)]
  have h {k : ℝ} {f' : Lineup C}
      (g : ∀ y ∈ f', lift k y.2 = p ∨ lift k y.2 = q)
      (a : x 1 = k) : inbox (spot x) f' = [] := by
    apply inbox_nil
    intro y u h
    have v := g y u
    rw [h,← a,lift_spot] at v
    exact v.elim e f
  unfold box
  split_ifs with _ t s
  · rw [h c t];exact .same _
  · rw [h d s];exact .same _
  · exact .enlarge
  · exact .same _
  exact .same _

theorem zone_through (i : End C) (a : u.1 ∈ Ioo (-3:ℝ) 3) (b : v.1 ∈ Ioo (-3:ℝ) 3) :
    Fills (zone i (lift 0 u) (lift 4 v)) (box (-3) 3 0 4 [(i,u)] [(i,v)]) := by
  apply zone_fills
  · simp only [box,lift_zero,lift_one,ite_eq_left a,ite_true,spot_lift,inbox]
  · simp only [box,lift_zero,lift_one,ite_eq_left b,ite_true,spot_lift,inbox,
      ite_eq_right (show (4:ℝ) ≠ 0 by norm_num)]
  · simp
  · simp

theorem zone_hook (i : End C) (a : u.1 ∈ Ioo (-3:ℝ) 3) (b : v.1 ∈ Ioo (-3:ℝ) 3)
    (d : u ≠ v) :
    Fills (zone i (lift 4 u) (lift 4 v))
      (box (-3) 3 0 4 [] [(Movies.flip i,u),(i,v)]) := by
  have t : (4:ℝ) ≠ 0 := by norm_num
  apply zone_fills
  · simp only [box,lift_zero,lift_one,ite_eq_left a,ite_true,spot_lift,inbox,
      ite_eq_right t,ite_eq_right d.symm]
    rcases i with ⟨_,_|_⟩ <;> rfl
  · simp only [box,lift_zero,lift_one,ite_eq_left b,ite_true,spot_lift,inbox,
      ite_eq_right t,ite_eq_right d]
  · simp
  · simp


theorem through {l : List E3} (i : End C) (a : u.1 ∈ Ioo (-3:ℝ) 3)
    (b : v.1 ∈ Ioo (-3:ℝ) 3) (t : Route (lift 0 u) (lift 4 v) l) :
    Deform (box (-3) 3 0 4 [(i,u)] [(i,v)]) (arc i (lift 0 u) (lift 4 v) l)
      (wires 0 4 [(i,u)] [(i,v)]) := by
  have r : Run (lift 0 u) (lift 4 v) := by
    refine ⟨t.higher,⟨a,?_⟩,⟨b,?_⟩,.inr ?_,.inl ?_⟩ <;>norm_num
  rw [wires_cons,wires_nil,sup_bot_eq]
  exact (t.shrink r i).widen (zone_through i a b)

end LeanK6.Divisibility.Bands
end

