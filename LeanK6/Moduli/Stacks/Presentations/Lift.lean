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

public import LeanK6.Moduli.Stacks.Presentations.Extend
public import LeanK6.Moduli.Stacks.Uniformization.Atlas

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Presentation.LinearCharts
open CategoryTheory Topology Set Filter Metric
open scoped ContDiff Classical
attribute [local instance] InnerProductSpace.complexToReal

variable {X : Presentation} (L : LinearCharts X)

variable {L} {p q : X.U.C} {r : X.R.C} {x y : X.V} {N : Set X.V} {φ : X.V → X.V}

structure Lift (L : LinearCharts X) (p q : X.U.C) (r : X.R.C) (N : Set X.V) (φ : X.V → X.V) :
    Prop where
  path : IsPathConnected N
  domain : N ⊆ L.disk q
  inside : ∀ z ∈ N, Inside L.c p q r z
  eq : EqOn φ (move L.c p q r) N
  range : MapsTo φ N (L.disk p)

namespace Lift

variable (h : L.Lift p q r N φ)

include h in
theorem hol (z : X.V) (hz : z ∈ N) : ContDiffWithinAt ℂ ∞ φ N z :=
  (h.inside z hz).hol.contDiffWithinAt.congr h.eq (h.eq hz)

include h in
theorem start (z : X.V) (hz : z ∈ N) :
    X.s.map (X.sectionAt r ((L.c q).e z)) = X.point (L.chart p (φ z)) := by
  rw [L.chart_on (h.range hz),h.eq hz,(h.inside z hz).read_move]
  rfl

include h in
theorem finish (z : X.V) (hz : z ∈ N) :
    X.t.map (X.sectionAt r ((L.c q).e z)) = X.point (L.chart q z) :=
  (h.inside z hz).hits.trans (L.chart_on (h.domain hz)).symm

def change : Uniformization.Changes X.atlas (L.chart p) (L.chart q) N φ where
  path := h.path
  cont := (show ContDiffOn ℂ ∞ φ N from h.hol).continuousOn
  app z hz := X.arrow (X.sectionAt r ((L.c q).e z)) (h.start z hz) (h.finish z hz)
  continuous := by
    apply (X.continuous_arrows _).mpr
    have k : ContinuousOn (fun z => X.sectionAt r ((L.c q).e z)) N :=
      fun z hz => (h.inside z hz).section_continuous.continuousWithinAt
    exact continuousOn_iff_continuous_domRestrict.mp k

theorem identifies (hy : y ∈ N) (f : L.chart p x ⟶ L.chart q y)
    (e : X.sectionAt r ((L.c q).e y) = X.raw f) : HEq (h.change.app y hy) f :=
  X.raw_heq _ _ e

end Lift

variable (L)

theorem near_arrow (hx : x ∈ L.disk p) (hy : y ∈ L.disk q)
    (f : L.chart p x ⟶ L.chart q y) :
    ∃ (N : Set X.V) (h : y ∈ N) (k : L.Lift p q (X.raw f) N (move L.c p q (X.raw f))),
      IsOpen N ∧ move L.c p q (X.raw f) y = x ∧ HEq (k.change.app y h) f := by
  have hs := (X.raw_s f).trans (L.chart_on hx)
  have ht := (X.raw_t f).trans (L.chart_on hy)
  have h := through L.c (L.in_source hx) (L.in_source hy) hs ht
  have eq := move_point L.c (L.in_source hx) hs ht
  have h' := h.hol.continuousAt.tendsto
  rw [eq] at h'
  have v := inter_mem (isOpen_ball.mem_nhds hy)
    (inter_mem h.nearby (h' (isOpen_ball.mem_nhds hx)))
  obtain ⟨ε,hε,b⟩ := Metric.mem_nhds_iff.mp v
  have hz : y ∈ ball y ε := mem_ball_self hε
  have k : L.Lift p q (X.raw f) (ball y ε) (move L.c p q (X.raw f)) :=
    ⟨(convex_ball _ _).isPathConnected ⟨_,hz⟩,fun _ e => (b e).1,
      fun _ e => (b e).2.1,fun _ _ => rfl,fun _ e => (b e).2.2⟩
  refine ⟨_,hz,k,isOpen_ball,eq,k.identifies hz f ?_⟩
  rw [← ht,X.sectionAt_self]

end LeanK6.Divisibility.Algebraic.Presentation.LinearCharts
end
