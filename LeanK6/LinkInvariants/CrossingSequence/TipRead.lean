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

public import LeanK6.LinkInvariants.CrossingSequence.Anchors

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

variable [Finite C] {R : Event (Vertex C n)} {c : C → D} {κ : Fin m → D}

theorem vertex_window (u : Fitted P v)
    (a : Valid (cycle C n) (xCoord v) (yCoord v) (zCoord v) R)
    (h : yCoord v w = R.height) (e : Slabs.EndsAt (cycle C n) w R.move.anchor) :
    Window (cycle C n) (xCoord v) (yCoord v) (yCoord v w) (xCoord v w) R.left R.right := by
  have t := a.window u.polygon.regular u.polygon.short
  rw [← h,Slabs.end_edge e ⟨u.polygon.diff⟩] at t
  exact t

theorem read_birth (u : Anchors P v c κ) (h : Profile P b es Y)
    (a : Valid (cycle C n) (xCoord v) (yCoord v) (zCoord v) R)
    (m : R.move = .birth w p q) :
    ∃ i, R.height = low P i 1 ∧ Tokens.record (cycle C n) (yCoord v) (along n c) R =
      some (Tokens.position i,.create (κ i) false) := by
  have g := a.action
  rw [m] at g
  cases g with
  | birth _ _ _ yt inc left right ord =>
    have t := vertex_window u.fit a yt (by rw [m]; exact inc.first)
    rw [← yt] at left right
    obtain ⟨i,e,k,f⟩ := born u h inc left right
    have z := h.bot i
    rw [e,node_x,node_y] at z
    have count := (rank u.fit h.rising t z).trans (count_outside i)
    have up' : up (cycle C n) (yCoord v) p = false :=
      left.up_end (by rw [k.left inc ord,Equiv.apply_symm_apply])
    have col : along n c p = κ i := by
      rw [k.left inc ord,← along_cycle n c ((cycle C n).symm w),Equiv.apply_symm_apply]
      exact f
    exact ⟨i,by rw [e,node_y,yt],by rw [Tokens.record,m,Tokens.mark,up',col,count]; rfl⟩

theorem read_death (u : Anchors P v c κ) (h : Profile P b es Y)
    (a : Valid (cycle C n) (xCoord v) (yCoord v) (zCoord v) R)
    (m : R.move = .death w p q) :
    ∃ i, R.height = high P i 1 ∧ Tokens.record (cycle C n) (yCoord v) (along n c) R =
      some (Tokens.position i,.erase) := by
  have g := a.action
  rw [m] at g
  cases g with
  | death _ _ _ yt inc left right ord =>
    have t := vertex_window u.fit a yt (by rw [m]; exact inc.first)
    rw [← yt] at left right
    obtain ⟨i,e⟩ := died u h inc left right
    have z := h.top i
    rw [e,node_x,node_y] at z
    have count := (rank u.fit h.rising t z).trans (count_outside i)
    exact ⟨i,by rw [e,node_y,yt],by rw [Tokens.record,m,Tokens.mark,count]; rfl⟩

end LeanK6.Divisibility.SweepRead
end

