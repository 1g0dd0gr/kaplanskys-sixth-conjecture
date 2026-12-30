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

public import LeanK6.LinkInvariants.HeightIntervals.Band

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

open Layering

def Free (y : V → ℝ) (c : ℝ) := ∀ i, y i ≠ c

structure SectionAt (σ : Equiv.Perm V) (x y z : V → ℝ) (c : ℝ)
    (X Y Z : V → ℝ) (t : ℝ) (l : List V) : Prop where
  clear : Free y c
  regular : ¬ Critical σ X Y t
  ctrl : Controls σ x y z c X Y Z t
  slice : Slice σ X Y t l

variable {l l' : List V} {X' Y' Z' : V → ℝ} {t' : ℝ}

theorem SectionAt.mem (p : SectionAt σ x y z c X Y Z t l) (i : V) :
    i ∈ l ↔ Active σ y i c := by
  rw [p.slice.mem]
  refine ⟨fun m => ?_,fun m => p.ctrl.active m⟩
  exact (p.ctrl.touches (active_closed m)).cases.resolve_right
    (not_or.mpr ⟨p.clear _,p.clear _⟩)

theorem SectionAt.perm (p : SectionAt σ x y z c X Y Z t l) (q : SectionAt σ x y z c X' Y' Z' t' l') :
    l.Perm l' :=
  (List.perm_ext_iff_of_nodup p.slice.nodup q.slice.nodup).mpr fun i => (p.mem i).trans (q.mem i).symm

theorem SectionAt.order (p : SectionAt σ x y z c X Y Z t l) (u : [i,j].Sublist l) :
    edgeAt σ x y i c ≤ edgeAt σ x y j c :=
  le_of_not_gt fun lt =>
    (p.ctrl.horizontal j i lt).not_gt ((List.pairwise_cons.mp (p.slice.sorted.sublist u)).1 j (by simp))

theorem SectionAt.flip (p : SectionAt σ x y z c X Y Z t l) (q : SectionAt σ x y z c X' Y' Z' t' l')
    (sep : Separated σ x y z) (u : [i,j].Sublist l) (v : [j,i].Sublist l') :
    edgeAt σ x y i c = edgeAt σ x y j c ∧ edgeAt σ z y i c ≠ edgeAt σ z y j c := by
  have ex := le_antisymm (p.order u) (q.order v)
  refine ⟨ex,fun ez => ?_⟩
  have ne : i ≠ j := by simpa using (p.slice.nodup.sublist u)
  have hi := (p.mem i).mp (u.subset (by simp))
  have hj := (p.mem j).mp (u.subset (by simp))
  obtain ⟨w,hw,_⟩ := sep _ (active_closed hi) (active_closed hj) ex ez ne
  exact p.clear w hw

variable [Finite V]

def Switch (D R : V → ℤ) (i j : V) : Prop :=
  ∃ o, Exchange R (.cross i j o) ∧ Respects D (.cross i j o)

def elevation (σ : Equiv.Perm V) (y z : V → ℝ) (c : ℝ) : V → ℤ :=
  rank (atLevel σ z y c) (fun _ => 0)

theorem elevation_lt (lt : edgeAt σ z y i c < edgeAt σ z y j c) :
    elevation σ y z c i < elevation σ y z c j :=
  Lower.rank_lt (.inl lt)

theorem elevation_eq (e : edgeAt σ z y i c = edgeAt σ z y j c) :
    elevation σ y z c i = elevation σ y z c j :=
  rank_eq.mpr ⟨e,rfl⟩

theorem switch_of_order (ctrl : Controls σ x y z h x y z c)
    (ex : edgeAt σ x y i c = edgeAt σ x y j c) (ez : edgeAt σ z y i c < edgeAt σ z y j c) :
    elevation σ y z c i < elevation σ y z c j ∧
      depth σ x y z h i ≤ depth σ x y z h j := by
  refine ⟨elevation_lt ez,?_⟩
  rcases lt_or_eq_of_le (le_of_not_gt (fun l => ez.not_gt (ctrl.vertical _ _ l))) with l|e
  · exact (depth_lt l).le
  exact (depth_eq.mpr ⟨e,ctrl.project ex⟩).le

theorem switches (p : SectionAt σ x y z c X Y Z t l) (q : SectionAt σ x y z c X' Y' Z' t' l')
    (sep : Separated σ x y z) (ctrl : Controls σ x y z h x y z c) :
    BySwaps (Switch (depth σ x y z h) (elevation σ y z c)) l l' := by
  apply BySwaps.of_inversions (p.perm q)
  intro i j u v
  obtain ⟨e,n⟩ := p.flip q sep u v
  rcases lt_or_gt_of_ne n with f|f
  · obtain ⟨w,g⟩ := switch_of_order ctrl e f
    exact ⟨false,⟨w.ne,iff_of_false (by decide) w.not_gt⟩,fun _ => iff_of_false (by decide) g.not_gt⟩
  obtain ⟨w,g⟩ := switch_of_order ctrl e.symm f
  exact ⟨true,⟨w.ne.symm,iff_of_true rfl w⟩,fun n => iff_of_true rfl (g.lt_of_ne n.symm)⟩

end LeanK6.Divisibility.Slabs
end

