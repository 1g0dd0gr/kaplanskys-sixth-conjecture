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

public import LeanK6.LinkInvariants.CrossingSequence.Vertex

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

structure Valley (v : C → Fin n → E3) (w : Vertex C n) : Prop where
  inY : yCoord v w < yCoord v ((cycle C n).symm w)
  outY : yCoord v w < yCoord v (cycle C n w)
  inX : xCoord v ((cycle C n).symm w) < xCoord v w
  outX : xCoord v w < xCoord v (cycle C n w)

structure Peak (v : C → Fin n → E3) (w : Vertex C n) : Prop where
  inY : yCoord v ((cycle C n).symm w) < yCoord v w
  outY : yCoord v (cycle C n w) < yCoord v w

structure Anchors (P : Leg m → ℝ → E3) (v : C → Fin n → E3) (c : C → D) (κ : Fin m → D) : Prop where
  fit : Fitted P v
  lower : ∀ i, ∃ w, low P i = node v w ∧ Valley v w ∧ c w.1 = κ i
  upper : ∀ i, ∃ w, high P i = node v w ∧ Peak v w

variable {c : C → D} {κ : Fin m → D}

theorem Valley.side (l : Valley v w) (h : Incident (cycle C n) w p q) :
    Above (cycle C n) (yCoord v) p (yCoord v w) := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact .inl l.inY
  exact .inr l.outY

theorem Peak.side (l : Peak v w) (h : Incident (cycle C n) w p q) :
    Below (cycle C n) (yCoord v) p (yCoord v w) := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact .inl l.inY
  exact .inr l.outY

theorem Valley.left (l : Valley v w) (h : Incident (cycle C n) w p q)
    (e : edgeSlope (cycle C n) (xCoord v) (yCoord v) p < edgeSlope (cycle C n) (xCoord v) (yCoord v) q) :
    p = (cycle C n).symm w := by
  rcases h with ⟨rfl,_⟩|⟨rfl,rfl⟩
  · rfl
  unfold edgeSlope LinkPosition.slope at e
  rw [Equiv.apply_symm_apply] at e
  exact (lt_asymm e ((div_neg_of_pos_of_neg (sub_pos.mpr l.inX) (sub_neg.mpr l.inY)).trans
    (div_pos (sub_pos.mpr l.outX) (sub_pos.mpr l.outY)))).elim

theorem born [Finite C] (u : Anchors P v c κ) (h : Profile P b es Y) (a : Incident (cycle C n) w p q)
    (l : Above (cycle C n) (yCoord v) p (yCoord v w))
    (r : Above (cycle C n) (yCoord v) q (yCoord v w)) :
    ∃ i, low P i = node v w ∧ Valley v w ∧ c w.1 = κ i := by
  obtain ⟨A,z|z⟩ := vertex_tip u.fit h.rising a (.inl ⟨l,r⟩)
  · rw [h.joined.bot] at z
    obtain ⟨j,x,y,f⟩ := u.lower (botIndex A)
    have e := vertex_unique u.fit.polygon (x.symm.trans z)
    subst j
    exact ⟨_,z,y,f⟩
  rw [h.joined.top] at z
  obtain ⟨j,x,y⟩ := u.upper (topIndex g A)
  have e := vertex_unique u.fit.polygon (x.symm.trans z)
  subst j
  exact (end_not_both a.first l (y.side a)).elim

theorem died [Finite C] (u : Anchors P v c κ) (h : Profile P b es Y) (a : Incident (cycle C n) w p q)
    (l : Below (cycle C n) (yCoord v) p (yCoord v w))
    (r : Below (cycle C n) (yCoord v) q (yCoord v w)) :
    ∃ i, high P i = node v w := by
  obtain ⟨A,z|z⟩ := vertex_tip u.fit h.rising a (.inr ⟨l,r⟩)
  · rw [h.joined.bot] at z
    obtain ⟨j,x,y,_⟩ := u.lower (botIndex A)
    have e := vertex_unique u.fit.polygon (x.symm.trans z)
    subst j
    exact (end_not_both a.first (y.side a) l).elim
  exact ⟨topIndex g A,(h.joined.top A).symm.trans z⟩

end LeanK6.Divisibility.SweepRead
end

