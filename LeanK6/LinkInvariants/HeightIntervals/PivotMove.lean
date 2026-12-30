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

public import LeanK6.LinkInvariants.HeightIntervals.Sides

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

def corner (k i j : V) (b c : Bool) : Move V :=
  if b then (if c then .pass k i j else .death k i j)
  else if c then .birth k i j else .pass k j i

theorem corner_move (r : Regular x y) (s : NoShort σ) (e : σ i = j)
    (z : V → ℝ) (h : ℝ) (o : LeftOf σ x y h i j)
    (D : up σ y i = true → up σ y j = false → h < y j)
    (B : up σ y i = false → up σ y j = true → y j < h) :
    AtMove σ x y z (y j) (corner j i j (up σ y i) (up σ y j)) := by
  have inc : Incident σ j i j := .inl ⟨(σ.symm_apply_eq.mpr e.symm).symm,rfl⟩
  have m := inc.meet r s
  have n := inc.slopes r s
  have il : up σ y i = true → Below σ y i (y j) := by
    intro a
    have q := of_decide_eq_true a
    rw [e] at q
    exact .inl q
  have ih : up σ y i = false → Above σ y i (y j) := by
    intro a
    have q := lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false a)) (r.inj.ne (s.step i)).symm
    rw [e] at q
    exact .inl q
  have jl : up σ y j = false → Below σ y j (y j) := fun a =>
    .inr (lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false a)) (r.inj.ne (s.step j)).symm)
  have jh : up σ y j = true → Above σ y j (y j) := fun a => .inr (of_decide_eq_true a)
  cases a : up σ y i <;> cases b : up σ y j
  · exact .pass _ _ _ rfl inc.symm (jl b) (ih a)
  · have l : edgeSlope σ x y i < edgeSlope σ x y j :=
      lt_of_not_ge fun g => lt_asymm o (lt_after m.symm (g.lt_of_ne n.symm) (B a b))
    exact .birth _ _ _ rfl inc (ih a) (jh b) l
  · have l : edgeSlope σ x y j < edgeSlope σ x y i :=
      lt_of_not_ge fun g => lt_asymm o (lt_before m.symm (g.lt_of_ne n) (D a b))
    exact .death _ _ _ rfl inc (il a) (jl b) l
  exact .pass _ _ _ rfl inc (il a) (jh b)

theorem valid_of_window {L R : List V} {m : Move V}
    (w : Window σ x y t c L R) (a : AtMove σ x y z t m) (r : Regular x y) (s : NoShort σ) :
    Valid σ x y z ⟨t,L,R,m⟩ := by
  obtain ⟨b,g⟩ := a.patch r s
  obtain rfl := w.core.unique g.core a.critical
  exact w.valid a g

namespace NearLane
variable (p : NearLane σ v x y X Y)
include p

theorem mid (u : OnLane σ v x y X Y t) :
    LeftOf σ X Y t (σ.symm v) (σ v) := by
  exact u.order _ _ (p.lane.short.pred _) (p.lane.short.step _).symm
    (by rw [LeftOf,p.lane.pred,p.lane.succ]; exact p.lane.lane.1)

theorem start_move (Z : V → ℝ) :
    AtMove σ X Y Z (Y v) (corner v (σ.symm v) v (up σ y (σ.symm v)) (up σ Y v)) := by
  have s := p.lane.short
  have h := p.mid p.finish
  rw [LeftOf,p.finish_eq] at h
  rw [← p.same _ (s.pred _)]
  exact corner_move p.reg s (σ.apply_symm_apply v) Z _ h
    (fun _ a => lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false a)) (p.reg.inj.ne (s.step v)).symm)
    (fun _ a => of_decide_eq_true a)

theorem finish_move (Z : V → ℝ) :
    AtMove σ X Y Z (Y (σ v))
      (corner (σ v) v (σ v) (up σ Y v) (up σ y (σ v))) := by
  have s := p.lane.short
  have h := p.mid p.start
  rw [LeftOf,p.start_eq] at h
  rw [← p.same _ (s.step v).symm]
  exact corner_move p.reg s rfl Z _ h (fun a _ => of_decide_eq_true a)
    (fun a _ => lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false a)) (p.reg.inj.ne (s.step v)).symm)

end NearLane


def nearEvent (v a c : V) (l r : List V) (b m d : Bool) (t : ℝ) : Event V :=
  ⟨t,l,slot (m != d) c ++ r,corner v a v b m⟩

def farEvent (v a c : V) (l r : List V) (b m d : Bool) (t : ℝ) : Event V :=
  ⟨t,l ++ slot (b != m) a,r,corner c v c m d⟩

namespace NearLane
variable (p : NearLane σ v x y X Y)
include p

theorem active_right :
    Active σ Y (σ v) (Y v) ↔ (up σ Y v != up σ y (σ v)) = true := by
  have s := p.lane.short
  have k := p.lane.tie.ne s (s.step v).symm
  have u := p.reg.inj.ne (s.step v)
  rw [Active,LinkPosition.up,LinkPosition.up]
  rcases lt_or_gt_of_ne k with e|e
  · have t := p.start.upper _ (p.lane.tie.2.1.trans_lt e)
    rcases lt_or_gt_of_ne u with f|f <;> simp [e,f,f.not_gt,t,t.not_gt]
  have t := p.start.lower _ (e.trans_eq p.lane.tie.2.1.symm)
  rcases lt_or_gt_of_ne u with f|f <;> simp [e.not_gt,f,f.not_gt,t,t.not_gt]

theorem active_left :
    Active σ Y (σ.symm v) (Y (σ v)) ↔ (up σ y (σ.symm v) != up σ Y v) = true := by
  have s := p.lane.short
  have k := p.lane.tie.ne s (s.pred v)
  have u := p.reg.inj.ne (s.step v)
  rw [σ.apply_symm_apply] at k
  rw [Active,LinkPosition.up,LinkPosition.up,σ.apply_symm_apply]
  rcases lt_or_gt_of_ne k with e|e
  · have t := p.finish.lower _ e
    rcases lt_or_gt_of_ne u with f|f <;> simp [e,f,f.not_gt,t,t.not_gt]
  have t := p.finish.upper _ e
  rcases lt_or_gt_of_ne u with f|f <;> simp [e.not_gt,f,f.not_gt,t,t.not_gt]

theorem near_valid {L R : List V} (w : Sides σ x y v L R) (Z : V → ℝ) :
    Valid σ X Y Z (nearEvent v (σ.symm v) (σ v) L R
      (up σ y (σ.symm v)) (up σ Y v) (up σ y (σ v)) (Y v)) :=
  valid_of_window ((w.strip p.start (fun e => e.ne_first rfl)).start p.reg p.lane.short
    p.active_right) (p.start_move Z) p.reg p.lane.short

theorem far_valid {L R : List V} (w : Sides σ x y v L R) (Z : V → ℝ) :
    Valid σ X Y Z (farEvent v (σ.symm v) (σ v) L R
      (up σ y (σ.symm v)) (up σ Y v) (up σ y (σ v)) (Y (σ v))) :=
  valid_of_window ((w.strip p.finish (fun e => e.ne_second rfl)).finish p.reg p.lane.short
    p.active_left) (p.finish_move Z) p.reg p.lane.short

end NearLane

end LeanK6.Divisibility.Slabs
end

