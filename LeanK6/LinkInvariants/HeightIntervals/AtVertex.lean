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

public import LeanK6.LinkInvariants.HeightIntervals.Controls
public import LeanK6.LinkInvariants.HeightOrdering.Moves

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
variable [Finite V] {e : Event V} {m : Move V}

theorem context_active (r : Regular X Y) (s : NoShort σ) (u : Valid σ X Y Z e)
    (w : i ∈ e.left ∨ i ∈ e.right) : Active σ Y i e.height := by
  have hb : i ∈ e.src := by simp only [Event.src,List.mem_append]; tauto
  have ha : i ∈ e.tgt := by simp only [Event.tgt,List.mem_append]; tauto
  obtain ⟨b,hb',g⟩ := clear_before r s e.height
  obtain ⟨a,ha',g'⟩ := clear_after r s e.height
  have left := ((u.before b hb' g).mem i).mp hb
  have right := ((u.after a ha' g').mem i).mp ha
  rcases left with ⟨l,v⟩|⟨l,v⟩ <;> rcases right with ⟨p,q⟩|⟨p,q⟩
  · exact .inl ⟨l.trans hb',ha'.trans q⟩
  · exact ((q.trans l).not_ge (hb'.trans ha').le).elim
  · exact ((q.trans l).not_ge (hb'.trans ha').le).elim
  exact .inr ⟨l.trans hb',ha'.trans q⟩

namespace Controls

variable (hy : Heights σ y) (iy : Function.Injective y) (s : Separated σ x y z)
    (r : Regular X Y) (sh : NoShort σ) (q : Controls σ x y z h X Y Z t)

include q hy in
theorem same_end (ht : Y v = t) (p : Incident σ v i j) :
    depth σ x y z h i = depth σ x y z h j :=
  q.pivot ht ▸ depth_incident hy p

include q s hy r sh in
theorem respects (u : AtMove σ X Y Z t m) : Respects (depth σ x y z h) m := by
  cases u with
  | birth _ _ _ ht p | death _ _ _ ht p | pass _ _ _ ht p => exact q.same_end hy ht p
  | cross i j _ H _ eo => exact fun _ => eo.trans (q.signs s r sh H).2

include q s iy in
theorem active_distinct (ht : Y v = t) (p : EndsAt σ v j) (a : Active σ Y i t) :
    depth σ x y z h i ≠ depth σ x y z h j := by
  have f : ∀ {k}, EndsAt σ v k → EndAt σ Y k t := by
    rintro k (u|u)
    · exact .inr ((congrArg Y u).trans ht)
    exact .inl ((congrArg Y u).trans ht)
  have ne : i ≠ j := by rintro rfl;exact (f p).not_active a
  have hv := q.pivot ht
  have hj : Touches σ y h j := hv ▸ end_touches p
  intro e
  obtain ⟨w,hw,z⟩ := depth_collision s (q.touches (active_closed a)) hj e ne
  have : w = v := iy (hw.trans hv.symm)
  subst w
  exact (f z.first).not_active a

end Controls

omit [Finite V] in
theorem at_vertex (u : AtMove σ X Y Z t m) (w : m.vertex = some v) :
    Y v = t ∧ ∃ i j, Incident σ v i j ∧
      (m = .birth v i j ∨ m = .death v i j ∨ m = .pass v i j) := by
  cases u with
  | birth a i j e p | death a i j e p | pass a i j e p =>
    have : a = v := Option.some.inj w
    subst v
    exact ⟨e,i,j,p,by tauto⟩
  | cross => contradiction

end LeanK6.Divisibility.Slabs
end

