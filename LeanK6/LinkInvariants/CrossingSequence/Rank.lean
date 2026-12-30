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

public import LeanK6.LinkInvariants.CrossingSequence.Coverage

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

def Through (P : Leg m → ℝ → E3) (v : C → Fin n → E3)
    (A : Leg m) (p : Vertex C n) (y : ℝ) :=
  Zone P A y ∧ ∃ t, AtHeight v p y t ∧ atY P A y = point v p t

namespace Through

theorem active (h : Through P v A p y) (u : Polygon v) :
    Active (cycle C n) (yCoord v) p y := by
  obtain ⟨t,k,_⟩ := h.2
  exact u.active_iff.mpr ⟨t,k,fun _ m => (m.parameter u).trans (k.parameter u).symm⟩

theorem horizontal (h : Through P v A p y) (u : Polygon v) :
    atY P A y 0 = edgeAt (cycle C n) (xCoord v) (yCoord v) p y := by
  obtain ⟨t,k,e⟩ := h.2
  rw [e,k.x u]

theorem depth (h : Through P v A p y) (u : Polygon v) :
    atY P A y 2 = edgeAt (cycle C n) (zCoord v) (yCoord v) p y := by
  obtain ⟨t,k,e⟩ := h.2
  rw [e,k.z u]

theorem one_leg (h : Through P v A p y) (k : Through P v B p y) (u : Fitted P v)
    (r : Rising P) : A = B := by
  obtain ⟨s,d,e⟩ := h.2
  obtain ⟨t,q,g⟩ := k.2
  have st := (d.parameter u.polygon).trans (q.parameter u.polygon).symm
  exact u.distinct r h.1 k.1 (by rw [e,g,st])

theorem one_edge (h : Through P v A p y) (k : Through P v A q y) (u : Polygon v) : p = q := by
  obtain ⟨s,d,e⟩ := h.2
  obtain ⟨t,q,g⟩ := k.2
  exact (point_injective u (Ioo_subset_Ico_self d.1) (Ioo_subset_Ico_self q.1) (e.symm.trans g)).1

end Through

variable {L R : List (Vertex C n)} {S : Leg m → Prop}

theorem leg_surj (u : Fitted P v) (r : Rising P)
    (k : Window (cycle C n) (xCoord v) (yCoord v) y x L R)
    (c : CountAt P S y x) (hs : S A) : ∃ p ∈ L, Through P v A p y := by
  obtain ⟨h,lt⟩ := (c A).mp hs
  rcases u.classify r h with ⟨p,e⟩|⟨p,t,a,b⟩
  · have eq : yCoord v p = y := by rw [← node_y,← e,(r.present h).2]
    have f := k.core.endpoint p (.inl eq)
    rw [e,node_x] at lt
    rw [← eq,edgeAt,xAt,sub_self,mul_zero,add_zero] at f
    exact (lt.ne f).elim
  have g : Through P v A p y := ⟨h,t,a,b⟩
  exact ⟨p,(k.memL p).mpr ⟨g.active u.polygon,(g.horizontal u.polygon).symm.trans_lt lt⟩,g⟩

theorem rank (u : Fitted P v) (r : Rising P)
    (k : Window (cycle C n) (xCoord v) (yCoord v) y x L R)
    (c : CountAt P S y x) : L.length = Nat.card {A // S A} := by
  have g (p : {p // p ∈ L}) : ∃ a : {A // S A}, Through P v a.val p.val y := by
    obtain ⟨m,q⟩ := (k.memL _).mp p.property
    obtain ⟨A,h⟩ := u.active r m
    have d : Through P v A p.val y := h
    exact ⟨⟨A,(c A).mpr ⟨d.1,(d.horizontal u.polygon).trans_lt q⟩⟩,d⟩
  choose f t using g
  have bij : Bijective f := by
    constructor
    · intro p q e
      have i := t p
      rw [e] at i
      exact Subtype.ext (i.one_edge (t q) u.polygon)
    intro a
    obtain ⟨p,h,d⟩ := leg_surj u r k c a.property
    exact ⟨⟨p,h⟩,Subtype.ext ((t ⟨p,h⟩).one_leg d u r)⟩
  have nd : L.Nodup := k.ordL.imp (by rintro i _ h rfl; exact lt_irrefl _ h)
  exact (Nat.card_fin _).symm.trans (Nat.card_congr
    ((List.Nodup.getEquiv L nd).trans (Equiv.ofBijective _ bij)))

end LeanK6.Divisibility.SweepRead
end

