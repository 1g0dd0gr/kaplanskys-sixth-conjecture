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

public import LeanK6.LinkInvariants.HeightIntervals.Single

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

open Turn (power cup_sum cap_sum)

theorem cross_two_fixed {f} (h : Swaps σ y color R [i,j] [i,j] f)
    {c : C} {o u : Bool} (hi : color i = c) (hj : color j = c)
    (ui : up σ y i = o) (uj : up σ y j = u) (A : V → ℤ) :
    Matches (crossTo A f) (power c o (A i) ⊚ power c u (A j)) := by
  rw [crossTo_wires h,gauge_two]
  exact (spin_at hi ui A).pair (spin_at hj uj A)

theorem cross_two_flipped {f} (h : Swaps σ y color R [i,j] [j,i] f)
    {c : C} {o u w : Bool} (hi : color i = c) (hj : color j = c)
    (ui : up σ y i = o) (uj : up σ y j = u) (he : Exchange R (.cross i j w)) (A : V → ℤ) :
    Matches (crossTo A f) (cross w (strand c o) (strand c u) ≫ (power c u (A j) ⊚ power c o (A i))) := by
  rw [crossTo,exchange_two h w he,gauge_two]
  refine Matches.stack ?_ ((spin_at hj uj A).pair (spin_at hi ui A))
  have match_cross {x y x' y' : Row C} (hx : x = x') (hy : y = y') :
      Matches (cross w x y) (cross w x' y') := by subst x' y'; rfl
  exact match_cross (by unfold strandAt; rw [hi,ui]) (by unfold strandAt; rw [hj,uj])

theorem fixed_birth {p q a b}
    (g : Picture σ y color K [bare (.birth v i j)] [] [i,j] p)
    (h : Picture σ y color L [bare (.birth v i j)] [] [i,j] q)
    (f : Swaps σ y color D [] [] a) (f' : Swaps σ y color R [i,j] [i,j] b)
    (e : K i + K j + (A i + A j) = L i + L j) : Square A a b p q := by
  obtain ⟨_,_,_,w,_⟩ := on_step g
  cases w with
  | cup _ _ _ _ hc ho =>
    rw [Square,crossTo_wires f,gauge,Category.id_comp]
    have u := compare_birth rfl hc.symm rfl ho g
    have v := compare_birth rfl hc.symm rfl ho h
    have k := cross_two_fixed f' rfl hc.symm rfl ho A
    apply ((u.stack k).cast v).mpr
    rw [Category.assoc,both_comp,Turn.add,Turn.add,cup_sum,cup_sum _ _ (L i),
      show (K i + A i) + (K j + A j) = L i + L j by omega]

theorem fixed_death {p q a b}
    (g : Picture σ y color K [bare (.death v i j)] [i,j] [] p)
    (h : Picture σ y color L [bare (.death v i j)] [i,j] [] q)
    (f : Swaps σ y color D [i,j] [i,j] a) (f' : Swaps σ y color R [] [] b)
    (e : A i + A j = 0) : Square A a b p q := by
  obtain ⟨_,_,_,w,_⟩ := on_step g
  cases w with
  | cap _ _ _ _ hc ho =>
    rw [Square,crossTo_wires f',gauge,Category.comp_id]
    have k := cross_two_fixed f hc rfl ho rfl A
    apply ((compare_death rfl rfl g).cast (k.stack (compare_death rfl rfl h))).mpr
    rw [cap_sum,e,Turn.zero,both_id,Category.id_comp]

theorem fixed_pass {p q a b}
    (g : Picture σ y color K [bare (.pass v i j)] [i] [j] p)
    (h : Picture σ y color L [bare (.pass v i j)] [i] [j] q)
    (f : Swaps σ y color D [i] [i] a) (f' : Swaps σ y color R [j] [j] b)
    (e : K j + A j = A i + L j) : Square A a b p q := by
  obtain ⟨_,_,_,w,_⟩ := on_step g
  cases w with
  | straight _ _ _ _ hc ho =>
    rw [Square,crossTo_wires f,crossTo_wires f',gauge_one,gauge_one]
    have u := compare_pass rfl rfl g
    have v := compare_pass rfl rfl h
    apply ((u.stack (spin_at hc.symm ho.symm A)).cast
      ((spin_at (i:=i) (color:=color) (σ:=σ) (y:=y) rfl rfl A).stack v)).mpr
    rw [Turn.add,Turn.add,e]

end LeanK6.Divisibility.Slabs
end

