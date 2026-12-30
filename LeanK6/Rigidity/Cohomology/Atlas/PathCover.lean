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

public import LeanK6.Rigidity.Cohomology.Atlas.PathClasses
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Path induction for open covers and a generator criterion for fundamental groups of
topological spaces.
-/
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace LeanK6.PeriodMaps.Atlas

variable {X G J : Type*} [TopologicalSpace X] [Group G]

namespace PathClasses
variable {o x y z : X}

theorem between (a b : I) (h : a ≤ b) :
    ∃ p : Path a b, ∀ t, p t ∈ Icc a b := by
  let p := Path.segment a.val b.val
  have he (t : I) : p t ∈ Icc a.val b.val := by
    have h' : Set.range p ⊆ Icc a.val b.val := by
      rw [show p = _ from rfl, Path.range_segment]
      exact (convex_Icc _ _).segment_subset (left_mem_Icc.mpr h) (right_mem_Icc.mpr h)
    exact h' (mem_range_self t)
  refine ⟨⟨⟨fun t => ⟨p t, a.property.1.trans (he t).1,(he t).2.trans b.property.2⟩,
    p.continuous.subtype_mk _⟩,Subtype.ext p.source,Subtype.ext p.target⟩,fun t => he t⟩

theorem path_induction (U : J → Set X) (op : ∀ i, IsOpen (U i)) (cov : ∀ x, ∃ i, x ∈ U i)
    (P : ∀ {x y : X}, Path x y → Prop)
    (short : ∀ {x y : X} (p : Path x y) (i), Set.range p ⊆ U i → P p)
    (join : ∀ {x y z : X} (p : Path x y) (q : Path y z), P p → P q → P (p.trans q))
    (congr : ∀ {x y : X} (p q : Path x y), p.Homotopic q → P p → P q)
    (p : Path x y) : P p := by
  obtain ⟨t,t0,mon,⟨m,tm⟩,sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun i => (op i).preimage p.continuous)
      (fun a _ => mem_iUnion.mpr (cov (p a)))
  have step (n : ℕ) : ∃ q : Path 0 (t n), P (q.map p.continuous) := by
    induction n with
    | zero =>
      rw [t0]
      obtain ⟨i,hi⟩ := cov (p 0)
      exact ⟨Path.refl 0,short _ i (by rintro _ ⟨_,rfl⟩; exact hi)⟩
    | succ n ih =>
      obtain ⟨q,hq⟩ := ih
      obtain ⟨i,hi⟩ := sub n
      obtain ⟨r,hr⟩ := between _ _ (mon n.le_succ)
      refine ⟨q.trans r,?_⟩
      rw [Path.map_trans]
      exact join _ _ hq (short _ i (by rintro _ ⟨s,rfl⟩; exact hi (hr s)))
  have last := step m
  rw [tm m le_rfl] at last
  obtain ⟨q,hq⟩ := last
  let r : Path (0 : I) 1 := ⟨⟨id,continuous_id⟩,rfl,rfl⟩
  letI : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace
    (Set.nonempty_Icc.mpr zero_le_one)
  have hr : P (r.map p.continuous) := congr _ _
    ((SimplyConnectedSpace.paths_homotopic q r).map ⟨p,p.continuous⟩) hq
  have cast : ∀ {a b a' b' : X} (u : Path a b) (ha : a' = a) (hb : b' = b),
      P u → P (u.cast ha hb) := by
    intros a b a' b' u ha hb h
    subst a'
    subst b'
    exact h
  exact cast _ p.source.symm p.target.symm hr

theorem window_join (a : Path o x) (p : Path x y) (b : Path o y)
    (q : Path y z) (c : Path o z) :
    loop ((a.trans (p.trans q)).trans c.symm) =
      loop ((b.trans q).trans c.symm) * loop ((a.trans p).trans b.symm) := by
  rw [← trans]
  apply hom
  have h : (((a.trans p).trans b.symm).trans ((b.trans q).trans c.symm)).Homotopy
      (((a.trans p).trans (b.symm.trans b)).trans (q.trans c.symm)) :=
    ((Path.Homotopy.refl _).hcomp (Path.Homotopy.transAssoc _ _ _)).trans
      ((Path.Homotopy.transAssoc _ _ _).trans
        (((Path.Homotopy.refl _).hcomp (Path.Homotopy.transAssoc _ _ _).symm).trans
           (Path.Homotopy.transAssoc _ _ _).symm))
  exact ((((Path.Homotopy.transAssoc _ _ _).symm.hcomp (Path.Homotopy.refl _)).trans
    (Path.Homotopy.transAssoc _ _ _)).trans
    ((((Path.Homotopy.transRefl _).symm.trans
      ((Path.Homotopy.refl _).hcomp (Path.Homotopy.reflSymmTrans b))).hcomp
        (Path.Homotopy.refl _)).trans h.symm))

theorem window_eq (a : Path o x) (p : Path x y) (b : Path o y)
    (hp : (a.trans p).Homotopic b) :
    loop ((a.trans p).trans b.symm) = 1 := by
  obtain ⟨h⟩ := hp
  rw [hom (h.hcomp (Path.Homotopy.refl _)),← hom (Path.Homotopy.reflTransSymm b),refl]

end PathClasses
end LeanK6.PeriodMaps.Atlas
