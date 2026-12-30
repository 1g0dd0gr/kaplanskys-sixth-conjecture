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

public import LeanK6.LinkInvariants.CrossingSequence.Section

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.SweepRead
open LinkLimit LinkApprox Framing LeanK6.Statements.Links
open Set Filter Topology Function Annulus Annulus.Leg Radial Spatial LinkPosition
open scoped Classical
variable {m n : ℕ} [NeZero n] {g : Equiv.Perm (Fin m)} {b : SpatialBraid.Travel g} {i j : Fin m}
    {s t u r a d ε x y z : ℝ} {C : Type*} {D : Type}
    {es : List (SpatialBraid.Event m)} {e : SpatialBraid.Event m} {A B : Leg m}
    {P : Leg m → ℝ → E3} {v : C → Fin n → E3}
    {p q w : Vertex C n} {Y : SpatialBraid.Event m → ℝ}

variable [Finite C] {o : Bool} {R : Event (Vertex C n)}

theorem read_cross (u : Fitted P v) (h : Profile P b es Y) (c : C → D)
    (a : Valid (cycle C n) (xCoord v) (yCoord v) (zCoord v) R)
    (m : R.move = .cross p q o) :
    ∃ e ∈ es, R.height = Y e ∧ Tokens.record (cycle C n) (yCoord v) (along n c) R =
      some (Tokens.crossing D e) := by
  have g := a.action
  have w := a.window u.polygon.regular u.polygon.short
  rw [m] at g w
  cases g with
  | cross _ _ _ hit ord test =>
    obtain ⟨A,B,d,r,n,me⟩ := hit_meet u h.rising hit
    obtain ⟨e,he,t,pr⟩ := h.accounts _ _ n _ me
    have mk := h.marked _ he
    rw [← t] at mk
    refine ⟨e,he,t,?_⟩
    rcases pr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have w' : Window (cycle C _) (xCoord v) (yCoord v) R.height
          (atY P (rise e.left) R.height 0) R.left R.right := by
        rw [d.horizontal u.polygon]
        exact w
      have count := (rank u h.rising w' mk.count).trans (count_before (h.transcript.checked _ he))
      have sign := mk.sign
      rw [r.depth u.polygon,d.depth u.polygon] at sign
      have eq : o = e.letter.over := Bool.eq_iff_iff.mpr (test.trans sign)
      rw [Tokens.record,m,Tokens.mark,count,eq]
      rfl
    · exact (lt_asymm ord (slope_order u h.rising r d mk.switch)).elim

omit [Finite C] in
theorem cross_critical (u : Fitted P v) (h : Profile P b es Y) (he : e ∈ es) :
    Critical (cycle C n) (xCoord v) (yCoord v) (Y e) := by
  have ne : rise e.left ≠ rise e.right := fun p =>
    (h.transcript.checked _ he).different (Leg.rise.inj p)
  obtain ⟨p,q,_,_,a⟩ := meet_hit u h.rising ne (h.marked _ he).switch.toMeet
  exact .inr ⟨p,q,a⟩

end LeanK6.Divisibility.SweepRead
end

