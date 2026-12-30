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

public import LeanK6.LinkInvariants.HeightIntervals.Rotation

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

abbrev strandAt (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C) (i : V) :=
  strand (color i) (up σ y i)

abbrev wiresAt (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C) (s : List V) :=
  flatten (row (label σ y color) s)

abbrev spin (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C) (A : V → ℤ) (i : V) :
    strandAt σ y color i ⟶ strandAt σ y color i :=
  Turn.power (color i) (up σ y i) (A i)

def gauge (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C) (A : V → ℤ) :
    (s : List V) → (wiresAt σ y color s ⟶ wiresAt σ y color s)
  | [] => 𝟙 _
  | i :: s => spin σ y color A i ⊚ gauge σ y color A s

def gauged (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C) (A D : V → ℤ) :
    (s : List V) → Diagram (port σ y color D s) (port σ y color D s)
  | [] => .wires _
  | i :: s => .pair (.single (D i) (spin σ y color A i)) (gauged σ y color A D s)

section
variable (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C) (A D : V → ℤ)

theorem full_gauge (s : List V) :
    Matches (gauged σ y color A D s).full (gauge σ y color A s) := by
  induction s with
  | nil => exact .refl _
  | cons i s ih =>
    rw [gauged,gauge]
    exact (Matches.refl (spin σ y color A i)).pair ih

theorem eval_gauge (s : List V) (P : Mask) :
    Matches ((gauged σ y color A D s).eval P) (gauge σ y color A (Layering.restrict D P s)) := by
  induction s with
  | nil => exact .refl _
  | cons i s ih =>
    rw [gauged,Diagram.eval_pair]
    change Matches (choose (spin σ y color A i) (P (D i)) ⊚ _) _
    have e : Layering.restrict D P (i :: s) = if P (D i) then i :: Layering.restrict D P s
        else Layering.restrict D P s := by simp [Layering.restrict,List.filter_cons]
    rw [e]
    cases P (D i)
    · exact ((Matches.refl (𝟙 (1 : Row C))).pair ih).trans (.of_eq (nil_both _))
    rw [ite_eq_left rfl,gauge]
    exact (Matches.refl _).pair ih

theorem gauge_one (i : V) : gauge σ y color A [i] = spin σ y color A i := by
  change spin σ y color A i ⊚ 𝟙 (1 : Row C) = _
  exact both_nil _

theorem gauge_two (i j : V) :
    gauge σ y color A [i,j] = (spin σ y color A i ⊚ spin σ y color A j) := by
  rw [gauge,gauge_one]

end

abbrev Bridge (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C) (s r : List V) :=
  Tangle C (row (label σ y color) s) (row (label σ y color) r)

def crossTo (A : V → ℤ) (p : Bridge σ y color s r) :=
  translate p ≫ gauge σ y color A r

def Square (A : V → ℤ) (a : Bridge σ y color s s') (b : Bridge σ y color r r')
    (p : Bridge σ y color s r) (q : Bridge σ y color s' r') : Prop :=
  translate p ≫ crossTo A b = crossTo A a ≫ translate q

theorem crossTo_unique {p q : Bridge σ y color s r} (f : Swaps σ y color D s r p)
    (g : Swaps σ y color D s r q) (A : V → ℤ) : crossTo A p = crossTo A q := by
  unfold crossTo
  rw [translate_eq (f.unique g)]

theorem crossTo_wires {a'} (p : Swaps σ y color D s s a') (A : V → ℤ) :
    crossTo A a' = gauge σ y color A s := by
  rw [crossTo,translate_eq p.closed,wires,Category.id_comp]


end LeanK6.Divisibility.Slabs
end

