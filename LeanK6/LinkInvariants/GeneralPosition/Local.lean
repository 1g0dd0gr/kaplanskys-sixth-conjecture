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
public import LeanK6.LinkInvariants.GeneralPosition.Window

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

variable {σ : Equiv.Perm V} {x y z : V → ℝ} {i j v : V} {t h : ℝ} {m : Move V}

theorem Incident.center (hv : Incident σ v i j) (r : Regular x y) (s : NoShort σ)
    (g : Clear σ x y (y v) h) (k : V) :
    Active σ y k h ∧ edgeAt σ x y k (y v) = x v ↔
      k = i ∧ Active σ y i h ∨ k = j ∧ Active σ y j h := by
  constructor
  · rintro ⟨a,e⟩
    have hk : EndAt σ y k (y v) := by
      by_contra hn
      exact r.no_vertex s ((g.stable hn).mp a) e
    have inc : σ k = v ∨ k = v := hk.elim (fun b => .inr (r.inj b)) (fun b => .inl (r.inj b))
    rcases (hv.mem k).mpr inc with rfl|rfl
    · exact .inl ⟨rfl,a⟩
    · exact .inr ⟨rfl,a⟩
  · rintro (⟨rfl,a⟩|⟨rfl,a⟩)
    · exact ⟨a,r.edgeAt_end s hv.first⟩
    · exact ⟨a,r.edgeAt_end s hv.second⟩

theorem Incident.center_before (hv : Incident σ v i j) (r : Regular x y) (s : NoShort σ)
    (g : Clear σ x y (y v) h) (le : h < y v) (k : V) :
    Active σ y k h ∧ edgeAt σ x y k (y v) = x v ↔
      k = i ∧ Below σ y i (y v) ∨ k = j ∧ Below σ y j (y v) := by
  rw [hv.center r s g, g.active_before le (hv.endAt y), g.active_before le (hv.symm.endAt y)]

theorem Incident.center_after (hv : Incident σ v i j) (r : Regular x y) (s : NoShort σ)
    (g : Clear σ x y (y v) h) (le : y v < h) (k : V) :
    Active σ y k h ∧ edgeAt σ x y k (y v) = x v ↔
      k = i ∧ Above σ y i (y v) ∨ k = j ∧ Above σ y j (y v) := by
  rw [hv.center r s g, g.active_after le (hv.endAt y), g.active_after le (hv.symm.endAt y)]

theorem Incident.meet (hv : Incident σ v i j) (r : Regular x y) (s : NoShort σ) :
    edgeAt σ x y i (y v) = edgeAt σ x y j (y v) :=
  (r.edgeAt_end s hv.first).trans (r.edgeAt_end s hv.second).symm

theorem Hit.center (H : Hit σ x y i j t) (r : Regular x y) (s : NoShort σ)
    (g : Clear σ x y t h) (k : V) :
    Active σ y k h ∧ edgeAt σ x y k t = edgeAt σ x y i t ↔ k = i ∨ k = j := by
  constructor
  · rintro ⟨a,e⟩
    by_cases hi : k = i
    · exact .inl hi
    have ne : ¬EndAt σ y k t := fun hk =>
      hk.elim (H.not_vertex r s k).symm (H.not_vertex r s (σ k)).symm
    have K : Hit σ x y k i t := ⟨hi,(g.stable ne).mp a,H.first,e⟩
    exact (K.unique H r s).elim (fun b => .inl b.1) (fun b => .inr b.1)
  · rintro (rfl | rfl)
    · exact ⟨g.active H.first,rfl⟩
    · exact ⟨g.active H.second,H.equal.symm⟩

theorem pair_sorted (lt : edgeAt σ x y i h < edgeAt σ x y j h) :
    [i,j].Pairwise (LeftOf σ x y h) := by
  simp [LeftOf,lt]

theorem AtMove.patch (a : AtMove σ x y z t m) (r : Regular x y) (s : NoShort σ) :
    ∃ c, Patch σ x y t c m := by
  cases a with
  | birth v i j yt hv hi hj ord =>
    subst t
    refine ⟨x v,r.core_vertex s v,?_,?_⟩
    · intro h le g
      refine ⟨fun k => ?_,.nil⟩
      rw [hv.center_before r s g le]
      simp [Move.src,(hv.endAt y).not_below hi,(hv.symm.endAt y).not_below hj]
    · intro h le g
      refine ⟨fun k => ?_,pair_sorted (lt_after (hv.meet r s) ord le)⟩
      rw [hv.center_after r s g le]
      simp [Move.tgt,hi,hj]
  | death v i j yt hv hi hj ord =>
    subst t
    refine ⟨x v,r.core_vertex s v,?_,?_⟩
    · intro h le g
      refine ⟨fun k => ?_,pair_sorted (lt_before (hv.meet r s) ord le)⟩
      rw [hv.center_before r s g le]
      simp [Move.src,hi,hj]
    · intro h le g
      refine ⟨fun k => ?_,.nil⟩
      rw [hv.center_after r s g le]
      simp [Move.tgt,(hv.endAt y).not_above hi,(hv.symm.endAt y).not_above hj]
  | pass v i j yt hv hi hj =>
    subst t
    refine ⟨x v,r.core_vertex s v,?_,?_⟩
    · intro h le g
      refine ⟨fun k => ?_,by simp [Move.src]⟩
      rw [hv.center_before r s g le]
      simp [Move.src,hi,(hv.symm.endAt y).not_below hj]
    · intro h le g
      refine ⟨fun k => ?_,by simp [Move.tgt]⟩
      rw [hv.center_after r s g le]
      simp [Move.tgt,hj,(hv.endAt y).not_above hi]
  | cross i j over H ord _ =>
    refine ⟨edgeAt σ x y i t,H.core r s,?_,?_⟩
    · intro h le g
      refine ⟨fun k => ?_,pair_sorted (lt_before H.equal ord le)⟩
      rw [H.center r s g]
      simp [Move.src]
    · intro h le g
      refine ⟨fun k => ?_,pair_sorted (lt_after H.equal.symm ord le)⟩
      rw [H.center r s g]
      simp [Move.tgt,or_comm]

theorem Critical.event [Finite V] (a : Critical σ x y t) (r : Regular x y)
    (s : NoShort σ) (z : V → ℝ) : ∃ e : Event V, e.height = t ∧ Valid σ x y z e := by
  obtain ⟨m,am⟩ := a.atMove r s z
  obtain ⟨c,p⟩ := am.patch r s
  obtain ⟨e,ht,_,he⟩ := p.event am
  exact ⟨e,ht,he⟩

end LeanK6.Divisibility.LinkPosition
end

