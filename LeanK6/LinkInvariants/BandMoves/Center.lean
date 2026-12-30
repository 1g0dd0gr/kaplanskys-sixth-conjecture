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

public import LeanK6.LinkInvariants.BandMoves.Walls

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

def entering {a b : Row C} (e : Step C a b) (x y z : ℝ) : Lineup C := match e with
  | .cup .. => []
  | .cap i => [(Movies.flip i,x,y),(i,x,y)]
  | .cross _ i j => [(i,x,y),(j,x,z)]

def leaving {a b : Row C} (e : Step C a b) (x y z : ℝ) : Lineup C := match e with
  | .cup i => [(i,x,y),(Movies.flip i,x,y)]
  | .cap .. => []
  | .cross _ i j => [(j,x,z),(i,x,y)]

def Depth {a b : Row C} (e : Step C a b) (y z : ℝ) : Prop := match e with
  | .cross s _ _ => if s then z < y else y < z
  | _ => True

variable {e : Step C a b} {x' y' z' : ℝ}

@[simp] theorem tags_entering (e : Step C a b) (x y z : ℝ) :
    tags (entering e x y z) = cells a := by cases e <;> simp [entering]

@[simp] theorem tags_leaving (e : Step C a b) (x y z : ℝ) :
    tags (leaving e x y z) = cells b := by cases e <;> simp [leaving]

theorem entering_x (e : Step C a b) (x y z : ℝ) : AtX x (entering e x y z) := by
  cases e <;> simp [AtX,entering]

theorem leaving_x (e : Step C a b) (x y z : ℝ) : AtX x (leaving e x y z) := by
  cases e <;> simp [AtX,leaving]

theorem Depth.mates (h : Depth e y z) (x : ℝ) : Mates (entering e x y z) (leaving e x y z) := by
  intro u
  cases e with
  | cup i =>
    by_cases f : (x,y) = u
    · simp only [entering,leaving,inbox,f,ite_true]
      exact .cup i
    simp only [entering,leaving,inbox,ite_eq_right f]
    exact .none
  | cap i =>
    by_cases f : (x,y) = u
    · simp only [entering,leaving,inbox,f,ite_true]
      exact .cap i
    simp only [entering,leaving,inbox,ite_eq_right f]
    exact .none
  | cross s i j =>
    have n : y ≠ z := by
      cases s
      · exact ne_of_lt h
      exact ne_of_gt h
    by_cases f : (x,y) = u
    · have g : (x,z) ≠ u := fun w => n (congrArg Prod.snd (f.trans w.symm))
      simp only [entering,leaving,inbox,ite_eq_left f,ite_eq_right g]
      exact .pass i
    by_cases g : (x,z) = u
    · simp only [entering,leaving,inbox,ite_eq_right f,ite_eq_left g]
      exact .pass j
    simp only [entering,leaving,inbox,ite_eq_right f,ite_eq_right g]
    exact .none

theorem Depth.move (a : Depth e y z) (b : Depth e y' z') (p : s ∈ Icc (0:ℝ) 1) :
    Depth e (blend y y' s) (blend z z' s) := by
  cases e with
  | cup | cap => trivial
  | cross w =>
    cases w
    · exact blend_lt a b p
    exact blend_lt a b p

theorem Depth.exists_for (e : Step C a b) : ∃ y z, Depth e y z := by
  cases e with
  | cup | cap => exact ⟨0,0,trivial⟩
  | cross s =>
    cases s
    · exact ⟨0,1,zero_lt_one⟩
    exact ⟨1,0,zero_lt_one⟩

theorem mix_entering (e : Step C a b) (s x y z x' y' z' : ℝ) :
    mix s (entering e x y z) (entering e x' y' z') =
      entering e (blend x x' s) (blend y y' s) (blend z z' s) := by cases e <;>rfl

theorem mix_leaving (e : Step C a b) (s x y z x' y' z' : ℝ) :
    mix s (leaving e x y z) (leaving e x' y' z') =
      leaving e (blend x x' s) (blend y y' s) (blend z z' s) := by cases e <;>rfl

end LeanK6.Divisibility.Bands
end

