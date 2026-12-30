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
public import LeanK6.LinkInvariants.GeneralPosition.Event

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

structure Core (σ : Equiv.Perm V) (x y : V → ℝ) (t c : ℝ) : Prop where
  endpoint : ∀ i, EndAt σ y i t → edgeAt σ x y i t = c
  crossing : ∀ i j, Hit σ x y i j t → edgeAt σ x y i t = c

structure Window (σ : Equiv.Perm V) (x y : V → ℝ) (t c : ℝ)
    (left right : List V) : Prop where
  core : Core σ x y t c
  memL : ∀ i, i ∈ left ↔ Active σ y i t ∧ edgeAt σ x y i t < c
  memR : ∀ i, i ∈ right ↔ Active σ y i t ∧ c < edgeAt σ x y i t
  ordL : left.Pairwise (LeftOf σ x y t)
  ordR : right.Pairwise (LeftOf σ x y t)

structure Center (σ : Equiv.Perm V) (x y : V → ℝ) (t c h : ℝ) (l : List V) : Prop where
  mem : ∀ i, i ∈ l ↔ Active σ y i h ∧ edgeAt σ x y i t = c
  sorted : l.Pairwise (LeftOf σ x y h)

structure Patch (σ : Equiv.Perm V) (x y : V → ℝ) (t c : ℝ) (m : Move V) : Prop where
  core : Core σ x y t c
  before : ∀ h, h < t → Clear σ x y t h → Center σ x y t c h m.src
  after : ∀ h, t < h → Clear σ x y t h → Center σ x y t c h m.tgt

variable {σ : Equiv.Perm V} {x y z : V → ℝ} {i j k v : V} {t c h : ℝ}
  {left mid right : List V} {m : Move V}

theorem Regular.core_vertex (r : Regular x y) (s : NoShort σ) (v : V) :
    Core σ x y (y v) (x v) := by
  constructor
  · intro i hi
    exact r.edgeAt_end s (hi.elim (fun e => .inr (r.inj e)) (fun e => .inl (r.inj e)))
  · exact fun _ _ H => (H.not_vertex r s v rfl).elim

theorem Hit.core (H : Hit σ x y i j t) (r : Regular x y) (s : NoShort σ) :
    Core σ x y t (edgeAt σ x y i t) := by
  constructor
  · intro k hk
    exact (hk.elim (H.not_vertex r s k).symm (H.not_vertex r s (σ k)).symm).elim
  · intro k l K
    rcases K.unique H r s with ⟨e,_⟩ | ⟨e,_⟩
    · rw [e]
    · rw [e,H.equal]

theorem Core.sorted_side [Finite V] (a : Core σ x y t c) (P : ℝ → Prop)
    (avoid : ¬P c) :
    ∃ l : List V, (∀ i, i ∈ l ↔ Active σ y i t ∧ P (edgeAt σ x y i t)) ∧
      l.Pairwise (LeftOf σ x y t) := by
  apply sorted_levels {i | Active σ y i t ∧ P (edgeAt σ x y i t)}
    (fun i => edgeAt σ x y i t) (Set.toFinite _)
  intro i hi j hj e
  by_contra ne
  have ei := a.crossing i j ⟨ne,hi.1,hj.1,e⟩
  exact avoid (ei ▸ hi.2)

theorem Core.window [Finite V] (a : Core σ x y t c) :
    ∃ left right, Window σ x y t c left right := by
  obtain ⟨l,ml,sl⟩ := a.sorted_side (· < c) (lt_irrefl _)
  obtain ⟨r,mr,sr⟩ := a.sorted_side (c < ·) (lt_irrefl _)
  exact ⟨l,r,a,ml,mr,sl,sr⟩

theorem Core.active (a : Core σ x y t c) (g : Clear σ x y t h)
    (hi : Active σ y i h) (ne : edgeAt σ x y i t ≠ c) : Active σ y i t :=
  (g.stable (fun e => ne (a.endpoint i e))).mp hi

theorem Window.slice (w : Window σ x y t c left right) (g : Clear σ x y t h)
    (p : Center σ x y t c h mid) : Slice σ x y h (left ++ mid ++ right) := by
  have al : ∀ i ∈ left, Active σ y i h := fun i hi => g.active ((w.memL i).mp hi).1
  have ar : ∀ i ∈ right, Active σ y i h := fun i hi => g.active ((w.memR i).mp hi).1
  have am : ∀ i ∈ mid, Active σ y i h := fun i hi => ((p.mem i).mp hi).1
  constructor
  · intro i
    rw [List.mem_append, List.mem_append]
    constructor
    · exact fun a => a.elim (fun b => b.elim (al i) (am i)) (ar i)
    · intro hi
      rcases lt_trichotomy (edgeAt σ x y i t) c with e|e|e
      · exact .inl (.inl ((w.memL i).mpr ⟨w.core.active g hi e.ne,e⟩))
      · exact .inl (.inr ((p.mem i).mpr ⟨hi,e⟩))
      · exact .inr ((w.memR i).mpr ⟨w.core.active g hi e.ne',e⟩)
  · have sl : left.Pairwise (LeftOf σ x y h) :=
      w.ordL.imp_of_mem fun hi hj => g.left (al _ hi) (al _ hj)
    have sr : right.Pairwise (LeftOf σ x y h) :=
      w.ordR.imp_of_mem fun hi hj => g.left (ar _ hi) (ar _ hj)
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨sl,p.sorted,?_⟩,sr,?_⟩
    · intro i hi j hj
      apply g.left (al i hi) (am j hj)
      exact ((w.memL i).mp hi).2.trans_eq ((p.mem j).mp hj).2.symm
    · intro i hi j hj
      have hR := ((w.memR j).mp hj).2
      rcases List.mem_append.mp hi with hi|hi
      · exact g.left (al i hi) (ar j hj) (((w.memL i).mp hi).2.trans hR)
      · exact g.left (am i hi) (ar j hj) (((p.mem i).mp hi).2.trans_lt hR)

theorem Patch.event [Finite V] (p : Patch σ x y t c m) (a : AtMove σ x y z t m) :
    ∃ e : Event V, e.height = t ∧ e.move = m ∧ Valid σ x y z e := by
  obtain ⟨left,right,w⟩ := p.core.window
  exact ⟨⟨t,left,right,m⟩,rfl,rfl,a,
    fun h le g => w.slice g (p.before h le g), fun h le g => w.slice g (p.after h le g)⟩

end LeanK6.Divisibility.LinkPosition
end

