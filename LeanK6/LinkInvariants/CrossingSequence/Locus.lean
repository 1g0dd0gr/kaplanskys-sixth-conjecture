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

public import LeanK6.LinkInvariants.RadialProjection.Profile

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

def node (v : C → Fin n → E3) (p : Vertex C n) := v p.1 p.2

omit [NeZero n] in
theorem node_x (v : C → Fin n → E3) (p : Vertex C n) : node v p 0 = xCoord v p := rfl
omit [NeZero n] in
theorem node_y (v : C → Fin n → E3) (p : Vertex C n) : node v p 1 = yCoord v p := rfl

@[simp] theorem start (v : C → Fin n → E3) (p : Vertex C n) :
    point v p 0 = node v p := blend_zero ..

@[simp] theorem stop (v : C → Fin n → E3) (p : Vertex C n) :
    point v p 1 = node v (cycle C n p) := blend_one ..

def piece (v : C → Fin n → E3) (p : Vertex C n) := point v p '' Icc (0 : ℝ) 1

structure Fitted (P : Leg m → ℝ → E3) (v : C → Fin n → E3) : Prop where
  polygon : Polygon v
  onto : ∀ c t, ∃ A, ∃ s ∈ band, P A s = polygonFin (v c) t
  within : ∀ A s, s ∈ band → ∃ c t, P A s = polygonFin (v c) t
  disjoint : ∀ A B s t, s ∈ core → t ∈ core → P A s = P B t → A = B
  ends : ∀ A, (∃ p, P A (-(1/4)) = node v p) ∧ (∃ p, P A (1/4) = node v p)

theorem point_injective (h : Polygon v) (hs : s ∈ Ico 0 1) (ht : t ∈ Ico 0 1)
    (e : point v p s = point v q t) : p = q ∧ s = t := by
  obtain ⟨a,b,c⟩ := polygonFin_edge_injective h.embedded hs ht e
  exact ⟨Prod.ext a b,c⟩

theorem interior_ne (h : Polygon v) (hs : s ∈ Ioo 0 1) (p q : Vertex C n) :
    point v p s ≠ node v q := by
  intro he
  rw [← start] at he
  exact hs.1.ne (point_injective h (Ioo_subset_Ico_self hs) (by norm_num) he).2.symm

theorem vertex_unique (h : Polygon v) (e : node v p = node v q) : p = q :=
  h.regular.inj (congrArg (fun x : E3 => x 1) e)

theorem closed_piece (v : C → Fin n → E3) (p : Vertex C n) : IsClosed (piece v p) := by
  have u : Continuous (point v p) := by unfold point blend; fun_prop
  exact (isCompact_Icc.image u).isClosed

theorem node_in_piece (h : Polygon v) (a : node v p ∈ piece v q) :
    q = p ∨ cycle C n q = p := by
  obtain ⟨t,⟨l,r⟩,e⟩ := a
  rcases l.eq_or_lt with rfl|l
  · rw [start] at e
    exact .inl (vertex_unique h e)
  rcases r.eq_or_lt with rfl|r
  · rw [stop] at e
    exact .inr (vertex_unique h e)
  exact (interior_ne h ⟨l,r⟩ _ _ e).elim

theorem interior_piece (h : Polygon v) (hs : s ∈ Ioo 0 1) (a : point v p s ∈ piece v q) : q = p := by
  obtain ⟨t,⟨l,r⟩,e⟩ := a
  rcases r.eq_or_lt with rfl|r
  · rw [stop] at e
    exact (interior_ne h hs _ _ e.symm).elim
  exact (point_injective h ⟨l,r⟩ (Ioo_subset_Ico_self hs) e).1

end LeanK6.Divisibility.SweepRead
end

