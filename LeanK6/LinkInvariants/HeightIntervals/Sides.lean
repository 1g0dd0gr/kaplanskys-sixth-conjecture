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

public import LeanK6.LinkInvariants.HeightIntervals.Gap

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

variable {L R : List V}

structure Sides (σ : Equiv.Perm V) (x y : V → ℝ) (v : V) (L R : List V) : Prop where
  lane : ClearLane σ x y v
  left : ∀ i, i ∈ L ↔ Active σ y i (y v) ∧ edgeAt σ x y i (y v) < x v
  right : ∀ i, i ∈ R ↔ Active σ y i (y v) ∧ x (σ v) < edgeAt σ x y i (y v)
  ordL : L.Pairwise (LeftOf σ x y (y v))
  ordR : R.Pairwise (LeftOf σ x y (y v))

theorem ClearLane.sides [Finite V] (h : ClearLane σ x y v) : ∃ L R, Sides σ x y v L R := by
  have k (P : V → Prop) := sorted_levels {i | Active σ y i (y v) ∧ P i}
    (fun i => edgeAt σ x y i (y v)) (Set.toFinite _) (by
      intro i a j b e
      exact by_contradiction fun n => h.single i j a.1 b.1 n e)
  obtain ⟨L,l,hl⟩ := k (fun i => edgeAt σ x y i (y v) < x v)
  obtain ⟨R,r,hr⟩ := k (fun i => x (σ v) < edgeAt σ x y i (y v))
  exact ⟨L,R,h,l,r,hl,hr⟩

theorem Sides.avoids (h : Sides σ x y v L R) : v ∉ L ∧ v ∉ R :=
  ⟨fun a => ((h.left v).mp a).1.ne_first rfl,fun a => ((h.right v).mp a).1.ne_first rfl⟩

structure Strips (σ : Equiv.Perm V) (X Y : V → ℝ) (v : V) (t : ℝ) (L R : List V) : Prop where
  mid : LeftOf σ X Y t (σ.symm v) (σ v)
  left : ∀ i ∈ L, Active σ Y i t ∧ LeftOf σ X Y t i (σ.symm v)
  right : ∀ i ∈ R, Active σ Y i t ∧ LeftOf σ X Y t (σ v) i
  ordL : L.Pairwise (LeftOf σ X Y t)
  ordR : R.Pairwise (LeftOf σ X Y t)
  full : ∀ i, Active σ Y i t → i ∈ L ∨ i ∈ R ∨ i = σ.symm v ∨ i = σ v

theorem Sides.strip (h : Sides σ x y v L R) (a : OnLane σ v x y X Y t)
    (e : ¬Active σ Y v t) : Strips σ X Y v t L R := by
  have l := h.lane
  have s := l.short
  have left (i : V) (hi : i ∈ L) := (active_away l.tie ((h.left i).mp hi).1).1
  have right (i : V) (hi : i ∈ R) := (active_away l.tie ((h.right i).mp hi).1).1
  refine ⟨a.order _ _ (s.pred _) (s.step _).symm ?_,?_,?_,?_,?_,?_⟩
  · rw [LeftOf,l.pred,l.succ]
    exact l.lane.1
  · intro i m
    obtain ⟨b,c⟩ := (h.left i).mp m
    exact ⟨a.through b,a.order _ _ (left _ m) (s.pred _) (by rw [LeftOf,l.pred]; exact c)⟩
  · intro i m
    obtain ⟨b,c⟩ := (h.right i).mp m
    exact ⟨a.through b,a.order _ _ (s.step _).symm (right _ m) (by rw [LeftOf,l.succ]; exact c)⟩
  · exact h.ordL.imp_of_mem fun hi hj => a.order _ _ (left _ hi) (left _ hj)
  · exact h.ordR.imp_of_mem fun hi hj => a.order _ _ (right _ hi) (right _ hj)
  intro i g
  rcases a.other g l.tie (by rintro rfl; exact e g) with b|b
  · rcases l.lane.2 i b with u|u
    · exact .inl ((h.left i).mpr ⟨b,u⟩)
    exact .inr (.inl ((h.right i).mpr ⟨b,u⟩))
  exact .inr (.inr b)

def slot (b : Bool) (i : V) : List V := if b then [i] else []

@[simp] theorem mem_slot {b : Bool} : i ∈ slot b j ↔ b = true ∧ i = j := by
  cases b <;> simp [slot]

theorem slot_order {r : V → V → Prop} (b : Bool) (i : V) : (slot b i).Pairwise r := by
  cases b <;> simp [slot]

namespace Strips
variable {b : Bool}

theorem start (u : Strips σ X Y v (Y v) L R) (r : Regular X Y) (s : NoShort σ)
    (h : Active σ Y (σ v) (Y v) ↔ b = true) :
    Window σ X Y (Y v) (X v) L (slot b (σ v) ++ R) := by
  have m := u.mid
  have e : edgeAt σ X Y (σ.symm v) (Y v) = X v := by simpa using r.edgeAt_second s (σ.symm v)
  unfold LeftOf at m
  rw [e] at m
  have l (i : V) (hi : i ∈ L) : edgeAt σ X Y i (Y v) < X v := (u.left i hi).2.trans_eq e
  have g (i : V) (hi : i ∈ R) := m.trans (u.right i hi).2
  refine ⟨r.core_vertex s _,?_,?_,u.ordL,List.pairwise_append.mpr ⟨slot_order _ _,u.ordR,?_⟩⟩
  · intro i
    refine ⟨fun hi => ⟨(u.left _ hi).1,l _ hi⟩,fun ⟨a,k⟩ => ?_⟩
    rcases u.full i a with q|q|rfl|rfl
    · exact q
    · exact (lt_asymm k (g i q)).elim
    · exact (k.ne e).elim
    exact (lt_asymm k m).elim
  · intro i
    rw [List.mem_append,mem_slot]
    constructor
    · rintro (⟨q,rfl⟩|q)
      · exact ⟨h.mpr q,m⟩
      exact ⟨(u.right _ q).1,g i q⟩
    rintro ⟨a,k⟩
    rcases u.full i a with q|q|rfl|rfl
    · exact (lt_asymm k (l i q)).elim
    · exact .inr q
    · exact (k.ne e.symm).elim
    exact .inl ⟨h.mp a,rfl⟩
  intro i hi j hj
  rw [(mem_slot.mp hi).2]
  exact (u.right j hj).2


theorem finish (u : Strips σ X Y v (Y (σ v)) L R) (r : Regular X Y) (s : NoShort σ)
    (h : Active σ Y (σ.symm v) (Y (σ v)) ↔ b = true) :
    Window σ X Y (Y (σ v)) (X (σ v)) (L ++ slot b (σ.symm v)) R := by
  have m := u.mid
  have e := edgeAt_first σ X Y (σ v)
  unfold LeftOf at m
  rw [e] at m
  have l (i : V) (hi : i ∈ L) := (u.left i hi).2.trans m
  have g (i : V) (hi : i ∈ R) : X (σ v) < edgeAt σ X Y i (Y (σ v)) :=
    e.symm.trans_lt (u.right i hi).2
  refine ⟨r.core_vertex s _,?_,?_,List.pairwise_append.mpr ⟨u.ordL,slot_order _ _,?_⟩,u.ordR⟩
  · intro i
    rw [List.mem_append,mem_slot]
    constructor
    · rintro (q|⟨q,rfl⟩)
      · exact ⟨(u.left _ q).1,l i q⟩
      exact ⟨h.mpr q,m⟩
    rintro ⟨a,k⟩
    rcases u.full i a with q|q|rfl|rfl
    · exact .inl q
    · exact (lt_asymm k (g i q)).elim
    · exact .inr ⟨h.mp a,rfl⟩
    exact (k.ne e).elim
  · intro i
    refine ⟨fun hi => ⟨(u.right _ hi).1,g _ hi⟩,fun ⟨a,k⟩ => ?_⟩
    rcases u.full i a with q|q|rfl|rfl
    · exact (lt_asymm k (l i q)).elim
    · exact q
    · exact (lt_asymm k m).elim
    exact (k.ne e.symm).elim
  intro i hi j hj
  rw [(mem_slot.mp hj).2]
  exact (u.left i hi).2

end Strips

end LeanK6.Divisibility.Slabs
end

