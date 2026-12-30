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

public import LeanK6.LinkInvariants.HeightIntervals.Fixed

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

open Turn (power weight)

theorem reverse_bend (c : C) (o w : Bool) (i j u v k l : ℤ)
    (e : i + j + (u + v) + weight (!w) = k + l) :
    (cup c o ≫ (power c o i ⊚ power c (!o) j)) ≫
      cross w (strand c o) (strand c (!o)) ≫ (power c (!o) v ⊚ power c o u) =
    Turn.birth c o ≫ (power c (!o) l ⊚ power c o k) := by
  have h : Turn.birth c o ≫ (power c (!o) l ⊚ power c o k) =
      Turn.birth c o ≫ (𝟙 (strand c (!o)) ⊚ power c o (l + k)) := by
    cases o
    · exact Turn.cup_sum c true l k
    exact Turn.cup_sum c false l k
  rw [h,Category.assoc,← Category.assoc (_ ⊚ _),natural,Category.assoc (cross w _ _),
    both_comp,Turn.add,Turn.add,Turn.cup_reverse,show weight (!w) + (j+v+(i+u)) = l+k by omega]

theorem flipped_birth {p q a b w}
    (g : Picture σ y color K [bare (.birth v i j)] [] [i,j] p)
    (h : Picture σ y color L [bare (.birth v j i)] [] [j,i] q)
    (f : Swaps σ y color D [] [] a) (f' : Swaps σ y color R [i,j] [j,i] b)
    (he : Exchange R (.cross i j w))
    (e : K i + K j + (A i + A j) + weight (!w) = L i + L j) : Square A a b p q := by
  obtain ⟨_,_,_,w',_⟩ := on_step g
  cases w' with
  | cup _ _ _ _ hc ho =>
    rw [Square,crossTo_wires f,gauge,Category.id_comp]
    have u := compare_birth rfl hc.symm rfl ho g
    have v := reversed_birth rfl hc.symm rfl ho h
    have k := cross_two_flipped f' rfl hc.symm rfl ho he A
    exact ((u.stack k).cast v).mpr (reverse_bend _ _ _ _ _ _ _ _ _ e)

theorem flipped_death {p q a b w}
    (g : Picture σ y color K [bare (.death v i j)] [i,j] [] p)
    (h : Picture σ y color L [bare (.death v j i)] [j,i] [] q)
    (f : Swaps σ y color D [i,j] [j,i] a) (f' : Swaps σ y color R [] [] b)
    (he : Exchange D (.cross i j w)) (e : weight (!w) + (A i + A j) = 0) :
    Square A a b p q := by
  obtain ⟨_,_,_,w',_⟩ := on_step g
  cases w' with
  | cap _ _ _ _ hc ho =>
    rw [Square,crossTo_wires f',gauge,Category.comp_id]
    have k := cross_two_flipped f hc rfl ho rfl he A
    have v := reversed_death (o:=up σ y j) hc ho h
    apply ((compare_death rfl rfl g).cast (k.stack v)).mpr
    rw [Category.assoc,Turn.cap_reverse,e,Turn.zero,both_id,Category.id_comp]

end LeanK6.Divisibility.Slabs
end

