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

public import LeanK6.LinkInvariants.HeightIntervals.LaneControl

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

theorem active_away (h : SingleTie y v (σ v)) (a : Active σ y i (y v)) :
    i ≠ v ∧ i ≠ σ.symm v ∧ i ≠ σ v := by
  refine ⟨fun b => a.ne_first (congrArg y b.symm),?_,fun b => a.ne_first (h.2.1.trans (congrArg y b.symm))⟩
  rintro rfl
  exact a.ne_second (by rw [σ.apply_symm_apply])

theorem pred_ne_succ (s : NoShort σ) (v : V) : σ.symm v ≠ σ v :=
  fun e => s.twice v (σ.symm_apply_eq.mp e)

namespace ClearLane

variable (l : ClearLane σ x y v)
include l

theorem pred : edgeAt σ x y (σ.symm v) (y v) = x v := by
  have e := xAt_second x y _ _ (l.tie.ne l.short (l.short.pred v))
  simpa [edgeAt] using e

theorem succ : edgeAt σ x y (σ v) (y v) = x (σ v) := by
  exact (congrArg (edgeAt σ x y (σ v)) l.tie.2.1).trans (edgeAt_first ..)

theorem distinct (a : Active σ y i (y v)) :
    edgeAt σ x y i (y v) ≠ x v ∧ edgeAt σ x y i (y v) ≠ x (σ v) := by
  rcases l.lane.2 _ a with e|e
  · exact ⟨e.ne,(e.trans l.lane.1).ne⟩
  exact ⟨(l.lane.1.trans e).ne',e.ne'⟩

theorem see (a : Active σ y i (y v) ∨ i = σ.symm v ∨ i = σ v)
    (b : Active σ y j (y v) ∨ j = σ.symm v ∨ j = σ v) (n : i ≠ j) :
    edgeAt σ x y i (y v) ≠ edgeAt σ x y j (y v) := by
  rcases a with a|rfl|rfl <;> rcases b with b|rfl|rfl
  · exact l.single _ _ a b n
  · rw [l.pred]; exact (l.distinct a).1
  · rw [l.succ]; exact (l.distinct a).2
  · rw [l.pred]; exact (l.distinct b).1.symm
  · exact (n rfl).elim
  · rw [l.pred,l.succ]; exact l.lane.1.ne
  · rw [l.succ]; exact (l.distinct b).2.symm
  · rw [l.pred,l.succ]; exact l.lane.1.ne'
  exact (n rfl).elim

end ClearLane

namespace NearLane
variable (p : NearLane σ v x y X Y)
include p

theorem start : OnLane σ v x y X Y (Y v) :=
  p.all _ fun h => h.elim (fun a => lt_irrefl _ a.1) (fun a => lt_irrefl _ a.1)

theorem finish : OnLane σ v x y X Y (Y (σ v)) :=
  p.all _ fun h => h.elim (fun a => lt_irrefl _ a.2) (fun a => lt_irrefl _ a.2)

theorem start_eq : edgeAt σ X Y (σ.symm v) (Y v) = edgeAt σ X Y v (Y v) := by
  simpa using p.reg.edgeAt_second p.lane.short (σ.symm v)

theorem finish_eq : edgeAt σ X Y (σ v) (Y (σ v)) = edgeAt σ X Y v (Y (σ v)) := by
  rw [edgeAt_first,p.reg.edgeAt_second p.lane.short]

theorem no_cross (u : OnLane σ v x y X Y t) (a : Hit σ X Y v i t) : False := by
  have s := p.lane.short
  have m := (u.other a.second p.lane.tie a.ne.symm).resolve_right (by
    rintro (rfl|rfl)
    · exact a.symm.disjoint p.reg s (σ.apply_symm_apply _)
    exact a.disjoint p.reg s rfl)
  have f : (LeftOf σ X Y (Y v) i v ∧ LeftOf σ X Y (Y (σ v)) i v) ∨
      (LeftOf σ X Y (Y v) v i ∧ LeftOf σ X Y (Y (σ v)) v i) := by
    unfold LeftOf
    rw [← p.start_eq,← p.finish_eq]
    rcases p.lane.lane.2 i m with h|h
    · exact .inl ⟨p.start.order _ _ a.ne.symm (s.pred _) (by rw [LeftOf,p.lane.pred]; exact h),
        p.finish.order _ _ a.ne.symm (s.step _).symm (by rw [LeftOf,p.lane.succ]; exact h.trans p.lane.lane.1)⟩
    exact .inr ⟨p.start.order _ _ (s.pred _) a.ne.symm (by rw [LeftOf,p.lane.pred]; exact p.lane.lane.1.trans h),
      p.finish.order _ _ (s.step _).symm a.ne.symm (by rw [LeftOf,p.lane.succ]; exact h)⟩
  have n := a.slopes p.reg s
  have g := a.first
  rcases g with ⟨b,c⟩|⟨b,c⟩
  · rcases lt_or_gt_of_ne n with k|k
    · exact f.elim (fun h => lt_asymm h.2 (lt_after a.equal k c))
        (fun h => lt_asymm h.1 (lt_before a.equal.symm k b))
    exact f.elim (fun h => lt_asymm h.1 (lt_before a.equal k b))
      (fun h => lt_asymm h.2 (lt_after a.equal.symm k c))
  rcases lt_or_gt_of_ne n with k|k
  · exact f.elim (fun h => lt_asymm h.1 (lt_after a.equal k c))
      (fun h => lt_asymm h.2 (lt_before a.equal.symm k b))
  exact f.elim (fun h => lt_asymm h.2 (lt_before a.equal k b))
    (fun h => lt_asymm h.1 (lt_after a.equal.symm k c))

theorem critical (h : ¬Outside σ Y v t) (a : Critical σ X Y t) :
    t = Y v ∨ t = Y (σ v) := by
  have u := p.all _ h
  rcases a with ⟨i,e⟩|⟨i,j,a⟩
  · rcases p.lane.tie.only (u.center e) with rfl|rfl
    · exact .inl e.symm
    exact .inr e.symm
  exfalso
  by_cases e : i = v
  · exact p.no_cross u (e ▸ a)
  by_cases f : j = v
  · exact p.no_cross u (f ▸ a.symm)
  rcases lt_or_gt_of_ne (p.lane.see (u.other a.first p.lane.tie e)
    (u.other a.second p.lane.tie f) a.ne) with l|l
  · exact (show edgeAt σ X Y i t < _ from u.order _ _ e f l).ne a.equal
  exact (show edgeAt σ X Y j t < _ from u.order _ _ f e l).ne a.equal.symm

end NearLane

end LeanK6.Divisibility.Slabs
end

