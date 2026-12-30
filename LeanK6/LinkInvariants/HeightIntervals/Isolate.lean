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

public import LeanK6.LinkInvariants.HeightIntervals.AtVertex
public import LeanK6.LinkInvariants.HeightOrdering.Isolated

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
variable {e : Event V} {w : V}

theorem EndsAt.unique (hy : Heights σ y) (e : EndsAt σ v i) (f : EndsAt σ w i)
    (eq : y v = y w) : v = w := by
  rcases e with rfl|rfl <;> rcases f with rfl|rfl
  · rfl
  · exact (hy.edge _ eq.symm).elim
  · exact (hy.edge _ eq).elim
  rfl

variable [Finite V]

theorem at_same_depth (hy : Heights σ y) (sep : Separated σ x y z) (vh : y v = h)
    (ti : Touches σ y h i) (de : depth σ x y z h i = depth σ x y z h v) :
    EndsAt σ v i := by
  by_cases ne : i = v
  · exact .inr ne
  subst h
  obtain ⟨w,hw,inc⟩ := depth_collision sep ti (end_touches (.inr rfl)) de ne
  exact (EndsAt.unique hy inc.second (.inr rfl) hw) ▸ inc.first

theorem depth_end (hy : Heights σ y) (vh : y v = h) (p : EndsAt σ v i) :
    depth σ x y z h i = depth σ x y z h v := by
  subst h
  rw [depth_eq,end_edge p hy,end_edge p hy,end_edge (.inr rfl) hy,end_edge (.inr rfl) hy]
  exact ⟨rfl,rfl⟩

theorem vertex_unique (hy : Heights σ y) (sep : Separated σ x y z) (vh : y v = h) (wh : y w = h)
    (de : depth σ x y z h v = depth σ x y z h w) : v = w := by
  have t : Touches σ y h v := vh ▸ end_touches (.inr rfl)
  exact (EndsAt.unique hy (.inr rfl) (at_same_depth hy sep wh t de) (vh.trans wh.symm))

namespace Controls

variable (hy : Heights σ y) (sep : Separated σ x y z)
    (r : Regular X Y) (sh : NoShort σ) (q : Controls σ x y z h X Y Z t)

include q sep hy in
theorem context (vt : Y v = t) (p : EndsAt σ v i) (u : Active σ Y j t) :
    depth σ x y z h j ≠ depth σ x y z h i := by
  intro eq
  have e := q.pivot vt
  have f := at_same_depth hy sep e (q.touches (active_closed u)) (eq.trans (depth_end hy e p))
  rcases f with rfl|rfl
  · exact (EndAt.not_active (.inr vt)) u
  exact (EndAt.not_active (.inl vt)) u

include sep hy r sh in
theorem isolated (ctrl : Controls σ x y z h X Y Z e.height)
    (u : Valid σ X Y Z e) : Isolated (depth σ x y z h) e := by
  have f := u.action
  unfold Isolated
  generalize e.move = m at f ⊢
  cases f with
  | birth _ _ _ ht p | death _ _ _ ht p | pass _ _ _ ht p =>
    exact fun _ hj => ctrl.context hy sep ht p.first (context_active r sh u hj)
  | cross _ _ _ H => exact (ctrl.signs sep r sh H).1

include q sep hy r sh in
theorem selection {m : Move V} (u : AtMove σ X Y Z t m) (d : ℤ) :
    selected (depth σ x y z h) (only d) m = true ↔
      ∃ v, m.vertex = some v ∧ y v = h ∧ depth σ x y z h v = d := by
  cases u with
  | birth v i j ht p | death v i j ht p | pass v i j ht p =>
    have hv := q.pivot ht
    simp [selected,only,Move.vertex,depth_end hy hv p.first,depth_end hy hv p.second,hv]
  | cross _ _ _ H =>
    simp only [selected,only,Bool.and_eq_true,decide_eq_true_eq,Move.vertex]
    exact ⟨fun e => ((q.signs sep r sh H).1 (e.1.trans e.2.symm)).elim,
      by rintro ⟨_,h,_⟩; contradiction⟩

end Controls

end LeanK6.Divisibility.Slabs
end

