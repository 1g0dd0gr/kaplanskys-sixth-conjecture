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

public import LeanK6.LinkInvariants.CrossingSequence.Locus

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

theorem Fitted.at_vertex (h : Fitted P v) (p : Vertex C n) :
    ∃ A, ∃ s ∈ band, P A s = node v p := by
  have e := polygonFin_grid (v p.1) p.2
  rw [node,← e]
  exact h.onto p.1 _

theorem Fitted.on_edge (h : Fitted P v) (p : Vertex C n) (hs : s ∈ Ioo 0 1) :
    ∃ A, ∃ t ∈ core, P A t = point v p s := by
  have e := polygonFin_edge (v p.1) p.2 (Ioo_subset_Icc_self hs)
  obtain ⟨A,t,ht,r⟩ := h.onto p.1 (((p.2.val : ℝ) + s) / n)
  have q : P A t = point v p s := r.trans e
  refine ⟨A,t,?_,q⟩
  rcases band_split ht with rfl|rfl|a
  · obtain ⟨i,ei⟩ := (h.ends A).1
    exact (interior_ne h.polygon hs _ _ (q.symm.trans ei)).elim
  · obtain ⟨i,ei⟩ := (h.ends A).2
    exact (interior_ne h.polygon hs _ _ (q.symm.trans ei)).elim
  exact a

theorem Fitted.segment (h : Fitted P v) (A : Leg m) (hs : s ∈ band) :
    ∃ p, ∃ t ∈ Ico 0 1, P A s = point v p t := by
  obtain ⟨c,t,e⟩ := h.within A s hs
  obtain ⟨i,u,q,r⟩ := polygonFin_cover (v c) t
  exact ⟨(c,i),u,q,e.trans r⟩

theorem Fitted.piece (h : Fitted P v) (A : Leg m) (hs : s ∈ band) :
    ∃ p, P A s ∈ SweepRead.piece v p := by
  obtain ⟨p,t,ht,q⟩ := h.segment A hs
  exact ⟨p,t,Ico_subset_Icc_self ht,q.symm⟩

theorem Fitted.classify (h : Fitted P v) (r : Rising P) (u : Zone P A y) :
    (∃ p, atY P A y = node v p) ∨ ∃ p t, AtHeight v p y t ∧ atY P A y = point v p t := by
  obtain ⟨t,k⟩ := r.present u
  obtain ⟨p,s,⟨a,d⟩,e⟩ := h.segment A (Ioo_subset_Icc_self t)
  change atY P A y = point v p s at e
  rcases a.eq_or_lt with rfl|l
  · exact .inl ⟨p,e.trans (start ..)⟩
  exact .inr ⟨p,s,⟨⟨l,d⟩,by rwa [← e]⟩,e⟩

theorem Fitted.active (h : Fitted P v) (r : Rising P) (a : Active (cycle C n) (yCoord v) p y) :
    ∃ A, Zone P A y ∧ ∃ t, AtHeight v p y t ∧ atY P A y = point v p t := by
  obtain ⟨t,m,_⟩ := h.polygon.active_iff.mp a
  obtain ⟨A,s,hs,e⟩ := h.on_edge p m.1
  have q : P A s 1 = y := by rw [e,m.2]
  exact ⟨A,q ▸ r.inside A hs,t,m,(r.eq _ (Ioo_subset_Icc_self hs) q).trans e⟩

theorem Fitted.distinct (h : Fitted P v) (r : Rising P)
    (a : Zone P A y) (d : Zone P B y) (e : atY P A y = atY P B y) : A = B :=
  h.disjoint _ _ _ _ (r.present a).1 (r.present d).1 e

theorem support [Finite C] (v : C → Fin n → E3) (p : E3) :
    ∀ᶠ q in 𝓝 p, ∀ i, q ∈ piece v i → p ∈ piece v i := by
  refine eventually_all.mpr fun i => ?_
  by_cases e : p ∈ piece v i
  · exact Eventually.of_forall fun _ _ => e
  exact ((closed_piece v i).isOpen_compl.eventually_mem e).mono fun _ r k => (r k).elim

end LeanK6.Divisibility.SweepRead
end

