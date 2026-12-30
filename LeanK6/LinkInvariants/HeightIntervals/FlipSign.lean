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

public import LeanK6.LinkInvariants.HeightIntervals.Balance
public import LeanK6.LinkInvariants.HeightIntervals.Flips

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

open FramingMotion
variable {X' Y' Z' : V → ℝ} {t' : ℝ}

theorem swapped_ne {f} (p : Swaps σ y color R [i,j] [j,i] f) (e : i ≠ j) : R i ≠ R j := by
  intro h
  have w := p.aligned (R j)
  simp [Layering.restrict,only,h,e] at w

theorem incident_ne (p : Incident σ v i j) (sh : NoShort σ) : i ≠ j := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact sh.pred _
  exact (sh.pred _).symm

theorem prev_ne (hy : Heights σ y) (v : V) : y (σ.symm v) ≠ y v := by
  simpa using hy.edge (σ.symm v)

variable [Finite V]

theorem change_birth {f} (hv : Heights σ y) (hb : y v < b)
    (g : AtMove σ X Y Z t (.birth v i j)) (g' : AtMove σ X' Y' Z' t' (.birth v j i))
    (p : Swaps σ y color (elevation σ y z b) [i,j] [j,i] f) (ne : i ≠ j) :
    ∃ w, Exchange (elevation σ y z b) (.cross i j w) ∧
      shift σ y z X Y X' Y' v = Turn.weight (!w) := by
  have n := swapped_ne p ne
  have h : edgeAt σ z y i b ≠ edgeAt σ z y j b := fun e => n (elevation_eq e)
  rw [shift,relativeCharge_birth_at z g (prev_ne hv v) hb,
    relativeCharge_birth_at z g' (prev_ne hv v) hb]
  rcases lt_or_gt_of_ne h with e|e
  · exact ⟨false,⟨n,iff_of_false (by decide) (elevation_lt e).not_gt⟩,by simp [e,e.not_gt,Turn.weight]⟩
  exact ⟨true,⟨n,iff_of_true rfl (elevation_lt e)⟩,by simp [e,e.not_gt,Turn.weight]⟩

theorem change_death {f} (hv : Heights σ y) (ha : a < y v)
    (g : AtMove σ X Y Z t (.death v i j)) (g' : AtMove σ X' Y' Z' t' (.death v j i))
    (p : Swaps σ y color (elevation σ y z a) [i,j] [j,i] f) (ne : i ≠ j) :
    ∃ w, Exchange (elevation σ y z a) (.cross i j w) ∧
      Turn.weight (!w) + shift σ y z X Y X' Y' v = 0 := by
  have n := swapped_ne p ne
  have h : edgeAt σ z y i a ≠ edgeAt σ z y j a := fun e => n (elevation_eq e)
  rw [shift,relativeCharge_death_at z g (prev_ne hv v) ha,
    relativeCharge_death_at z g' (prev_ne hv v) ha]
  rcases lt_or_gt_of_ne h with e|e
  · exact ⟨false,⟨n,iff_of_false (by decide) (elevation_lt e).not_gt⟩,by simp [e,e.not_gt,Turn.weight]⟩
  exact ⟨true,⟨n,iff_of_true rfl (elevation_lt e)⟩,by simp [e,e.not_gt,Turn.weight]⟩

end LeanK6.Divisibility.Slabs
end

