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

public import LeanK6.LinkInvariants.HeightIntervals.Levels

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

open Finset

def Lower (z x : V → ℝ) (i j : V) := z i < z j ∨ (z i = z j ∧ x i < x j)

theorem Lower.trans (a : Lower z x i j) (b : Lower z x j k) : Lower z x i k := by
  rcases a with a|⟨e,a⟩ <;> rcases b with b|⟨u,b⟩
  · exact .inl (a.trans b)
  · exact .inl (a.trans_eq u)
  · exact .inl (e.trans_lt b)
  exact .inr ⟨e.trans u,a.trans b⟩

theorem Lower.irrefl (z x : V → ℝ) (i : V) : ¬ Lower z x i i :=
  fun h => h.elim (lt_irrefl _) (fun a => lt_irrefl _ a.2)

variable [Finite V]

def rank (z x : V → ℝ) (i : V) : ℤ :=
  letI := Fintype.ofFinite V
  ((univ.filter fun j => Lower z x j i).card : ℤ)

theorem Lower.rank_lt (h : Lower z x i j) : rank z x i < rank z x j := by
  let := Fintype.ofFinite V
  unfold rank
  apply Int.ofNat_lt.mpr
  apply Finset.card_lt_card
  refine ⟨fun k hk => ?_,fun he => ?_⟩
  · obtain ⟨a,b⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨a,b.trans h⟩
  · exact Lower.irrefl z x i (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ i,h⟩))).2

theorem rank_eq : rank z x i = rank z x j ↔ z i = z j ∧ x i = x j := by
  constructor
  · intro e
    have a : ¬Lower z x i j := fun h => h.rank_lt.ne e
    have b : ¬Lower z x j i := fun h => h.rank_lt.ne e.symm
    have h := le_antisymm (le_of_not_gt (fun v => b (.inl v))) (le_of_not_gt (fun v => a (.inl v)))
    exact ⟨h,le_antisymm (le_of_not_gt (fun v => b (.inr ⟨h.symm,v⟩)))
      (le_of_not_gt (fun v => a (.inr ⟨h,v⟩)))⟩
  · rintro ⟨c,d⟩
    let := Fintype.ofFinite V
    have h : (fun k => Lower z x k i) = (fun k => Lower z x k j) := by
      funext k
      simp only [Lower,c,d]
    exact congrArg (fun P : V → Prop => ((Finset.univ.filter P).card : ℤ)) h

def atLevel (σ : Equiv.Perm V) (x y : V → ℝ) (h : ℝ) (i : V) : ℝ :=
  edgeAt σ x y i h

def depth (σ : Equiv.Perm V) (x y z : V → ℝ) (h : ℝ) : V → ℤ :=
  rank (atLevel σ z y h) (atLevel σ x y h)

theorem depth_eq : depth σ x y z h i = depth σ x y z h j ↔
    edgeAt σ z y i h = edgeAt σ z y j h ∧ edgeAt σ x y i h = edgeAt σ x y j h :=
  rank_eq

theorem depth_lt (u : edgeAt σ z y i h < edgeAt σ z y j h) :
    depth σ x y z h i < depth σ x y z h j :=
  Lower.rank_lt (.inl u)

theorem depth_incident (hy : Heights σ y) (e : Incident σ v i j) :
    depth σ x y z (y v) i = depth σ x y z (y v) j := by
  rw [depth_eq,end_edge e.first hy,end_edge e.second hy,end_edge e.first hy,end_edge e.second hy]
  exact ⟨rfl,rfl⟩

theorem depth_collision (s : Separated σ x y z)
    (hi : Touches σ y h i) (hj : Touches σ y h j)
    (e : depth σ x y z h i = depth σ x y z h j) (ne : i ≠ j) :
    ∃ v, y v = h ∧ Incident σ v i j :=
  s _ hi hj (depth_eq.mp e).2 (depth_eq.mp e).1 ne

end LeanK6.Divisibility.Slabs
end

