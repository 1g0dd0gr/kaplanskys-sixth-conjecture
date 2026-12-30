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

public import LeanK6.LinkInvariants.CrossingSequence.Rank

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

theorem meet_interior (u : Fitted P v) (r : Rising P) (a : A ≠ B) (h : Meet P A B y) :
    ∃ p, Through P v A p y := by
  rcases u.classify r h.first with ⟨p,e⟩|⟨p,t,d,f⟩
  · have hy : yCoord v p = y := by rw [← node_y,← e,(r.present h.first).2]
    rcases u.classify r h.second with ⟨q,k⟩|⟨q,s,c,k⟩
    · have hq : yCoord v q = y := by rw [← node_y,← k,(r.present h.second).2]
      have pq := u.polygon.regular.inj (hy.trans hq.symm)
      exact (a (u.distinct r h.first h.second (by rw [e,k,pq]))).elim
    have g : Through P v B q y := ⟨h.second,s,c,k⟩
    have act := g.active u.polygon
    have x := (g.horizontal u.polygon).symm.trans h.tie.symm
    rw [e,node_x] at x
    rw [← hy] at x act
    exact (u.polygon.regular.no_vertex u.polygon.short act x).elim
  exact ⟨p,h.first,t,d,f⟩

theorem meet_hit (u : Fitted P v) (r : Rising P) (a : A ≠ B) (h : Meet P A B y) :
    ∃ p q, Through P v A p y ∧ Through P v B q y ∧
      Hit (cycle C n) (xCoord v) (yCoord v) p q y := by
  obtain ⟨p,hp⟩ := meet_interior u r a h
  obtain ⟨q,hq⟩ := meet_interior u r a.symm h.symm
  refine ⟨p,q,hp,hq,fun e => a (hp.one_leg (e.symm ▸ hq) u r),
    hp.active u.polygon,hq.active u.polygon,?_⟩
  rw [← hp.horizontal u.polygon,← hq.horizontal u.polygon,h.tie]

theorem hit_meet (u : Fitted P v) (r : Rising P)
    (h : Hit (cycle C n) (xCoord v) (yCoord v) p q y) :
    ∃ A B, Through P v A p y ∧ Through P v B q y ∧ A ≠ B ∧ Meet P A B y := by
  obtain ⟨A,a⟩ := u.active r h.first
  obtain ⟨B,c⟩ := u.active r h.second
  have x : Through P v A p y := a
  have z : Through P v B q y := c
  refine ⟨A,B,x,z,fun e => h.ne (x.one_edge (e.symm ▸ z) u.polygon),x.1,z.1,?_⟩
  rw [x.horizontal u.polygon,z.horizontal u.polygon,h.equal]

theorem local_through [Finite C] (u : Fitted P v) (r : Rising P) (a : Through P v A p y) :
    ∀ᶠ t in 𝓝 y, Through P v A p t := by
  obtain ⟨s,c,e⟩ := a.2
  have k := (r.atY_tendsto a.1).eventually (support v _)
  filter_upwards [k,isOpen_Ioo.eventually_mem a.1] with t m f
  obtain ⟨q,x,hx,l⟩ := u.segment A (Ioo_subset_Icc_self (r.present f).1)
  change atY P A t = point v q x at l
  have i : atY P A y ∈ piece v q := m q ⟨_,Ico_subset_Icc_self hx,l.symm⟩
  rw [e] at i
  have d := interior_piece u.polygon c.1 i
  subst q
  refine ⟨f,x,⟨⟨?_,hx.2⟩,l ▸ (r.present f).2⟩,l⟩
  rcases hx.1.eq_or_lt with rfl|p
  · have h := m ((cycle C n).symm p) ⟨1,by norm_num,by rw [stop,Equiv.apply_symm_apply, l,start]⟩
    rw [e] at h
    exact (u.polygon.short.pred p (interior_piece u.polygon c.1 h)).elim
  exact p

theorem slope_order [Finite C] (u : Fitted P v) (r : Rising P) (a : Through P v A p y)
    (d : Through P v B q y) (h : Switch P A B y) :
    edgeSlope (cycle C n) (xCoord v) (yCoord v) q < edgeSlope (cycle C n) (xCoord v) (yCoord v) p := by
  have g := (local_through u r a).and (local_through u r d)
  obtain ⟨t,k,⟨c,f⟩,lt⟩ := ((show ∀ᶠ t in 𝓝[>] y, y < t from self_mem_nhdsWithin).and
    ((g.filter_mono nhdsWithin_le_nhds).and h.order)).exists
  have xy := h.tie
  rw [a.horizontal u.polygon,d.horizontal u.polygon] at xy
  rw [c.horizontal u.polygon,f.horizontal u.polygon] at lt
  unfold edgeAt xAt at xy lt
  unfold edgeSlope
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr k).le
  linarith only [xy,lt]

end LeanK6.Divisibility.SweepRead
end

