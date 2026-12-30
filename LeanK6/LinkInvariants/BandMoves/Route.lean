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

public import LeanK6.LinkInvariants.BandMoves.Divide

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

def Inner (p : E3) := p 0 ∈ Ioo (-3:ℝ) 3 ∧ p 1 ∈ Ioo (0:ℝ) 4

def Frame (p : E3) := p 0 ∈ Ioo (-3:ℝ) 3 ∧ p 1 ∈ Icc (0:ℝ) 4

structure Run (p q : E3) : Prop where
  higher : p 2 < q 2
  start : Frame p
  finish : Frame q
  lower : 0 < p 1 ∨ 0 < q 1
  upper : p 1 < 4 ∨ q 1 < 4

theorem Inner.frame (m : Inner p) : Frame p := ⟨m.1,Ioo_subset_Icc_self m.2⟩

theorem Run.first (a : Frame p) (b : Inner q) (c : p 2 < q 2) : Run p q :=
  ⟨c,a,b.frame,.inr b.2.1,.inr b.2.2⟩

theorem Run.last (a : Inner p) (b : Frame q) (c : p 2 < q 2) : Run p q :=
  ⟨c,a.frame,b,.inl a.2.1,.inl a.2.2⟩

theorem Inner.blend_in (a : Inner p) (b : Inner q) (t : s ∈ Icc (0:ℝ) 1) :
    Inner (blend p q s) :=
  ⟨Bands.blend_in a.1 b.1 t,Bands.blend_in a.2 b.2 t⟩

theorem open_blend (a : h ∈ Icc (0:ℝ) 4) (b : k ∈ Icc (0:ℝ) 4)
    (c : 0 < h ∨ 0 < k) (d : h < 4 ∨ k < 4) (t : s ∈ Ioo (0:ℝ) 1) :
    blend h k s ∈ Ioo (0:ℝ) 4 := by
  rw [blend_real]
  have m := sub_pos.mpr t.2
  constructor
  · rcases c with l|l
    · exact add_pos_of_pos_of_nonneg (mul_pos m l) (mul_nonneg t.1.le b.1)
    exact add_pos_of_nonneg_of_pos (mul_nonneg m.le a.1) (mul_pos t.1 l)
  calc
    _ < (1-s)*4 + s*4 := by
      rcases d with l|l
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left l m) (mul_le_mul_of_nonneg_left b.2 t.1.le)
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left a.2 m.le) (mul_lt_mul_of_pos_left l t.1)
    _ = _ := by ring

theorem Run.inside (a : Run p q) (t : s ∈ Ioo (0:ℝ) 1) :
    Inner (blend p q s) ∧ blend p q s 2 ∈ Ioo (p 2) (q 2) :=
  ⟨⟨blend_in a.start.1 a.finish.1 (Ioo_subset_Icc_self t),
    open_blend a.start.2 a.finish.2 a.lower a.upper t⟩,blend_strict a.higher t⟩

def zone (i : End C) (p q : E3) : Site C := fun r =>
  if r = p then gate true [i] else
  if r = q then gate false [i] else
  if Inner r ∧ r 2 ∈ Ioo (p 2) (q 2) then .free else .blank

theorem zone_join (i : End C) (b : Inner r) (k : r 2 ∈ Ioo (p 2) (q 2)) :
    Fits (zone i p r) (zone i r q) (zone i p q) := by
  intro a
  by_cases f : a = r
  · subst a
    have u : r ≠ p := fun h => k.1.ne' (congrArg (fun v : E3 => v 2) h)
    have v : r ≠ q := fun h => k.2.ne (congrArg (fun t : E3 => t 2) h)
    simp only [zone,ite_true,ite_eq_right u,ite_eq_right v,ite_eq_left (And.intro b k)]
    rcases i with ⟨d,_|_⟩
    · exact .direct d
    exact .reverse d
  rcases lt_or_ge (a 2) (r 2) with t|t
  · have v : a ≠ q := fun h => (t.trans k.2).ne (congrArg (fun v : E3 => v 2) h)
    have e : a 2 ∈ Ioo (p 2) (r 2) ↔ a 2 ∈ Ioo (p 2) (q 2) := by simp [t,t.trans k.2]
    simp only [zone,ite_eq_right f,ite_eq_right v,e,
      ite_eq_right (show ¬(Inner a ∧ a 2 ∈ Ioo (r 2) (q 2)) from fun u => t.not_ge u.2.1.le)]
    exact .left (.same _)
  have u : a ≠ p := fun h => (k.1.trans_le t).ne' (congrArg (fun v : E3 => v 2) h)
  have x : zone i p r a = .blank := by
    simp only [zone,ite_eq_right u,ite_eq_right f,
      ite_eq_right (show ¬ (Inner a ∧ a 2 ∈ Ioo (p 2) (r 2)) from fun x => t.not_gt x.2.2)]
  rw [x]
  apply Port.Fits.right
  simp only [zone,ite_eq_right f,ite_eq_right u]
  have v := k.1.trans_le t
  by_cases h : a = q
  · rw [ite_eq_left h,ite_eq_left h];exact .same _
  rw [ite_eq_right h,ite_eq_right h]
  rcases t.eq_or_lt with l|l
  · simp only [mem_Ioo,← l,lt_self_iff_false,false_and,and_false,ite_false]
    split_ifs
    · exact .enlarge
    exact .same _
  have e : a 2 ∈ Ioo (r 2) (q 2) ↔ a 2 ∈ Ioo (p 2) (q 2) := by simp [v,l]
  simp only [e]
  exact .same _

end LeanK6.Divisibility.Bands
end

