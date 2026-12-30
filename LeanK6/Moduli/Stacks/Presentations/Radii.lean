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

public import LeanK6.Moduli.Stacks.Presentations.LinearCharts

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

structure Small (p : X.U.C) (r : ℝ) : Prop where
  pos : 0 < r
  domain : closedBall 0 r ⊆ (L.c p).e.source
  smooth : ContDiffOn ℝ ∞ (L.a p) (ball 0 r)
  symm : ∀ x ∈ ball (0 : X.V) r, ∀ v w,
    Inner.inner ℂ (L.a p x v) w = Inner.inner ℂ v (L.a p x w)
  posdef : ∀ x ∈ ball (0 : X.V) r, ∀ v, v ≠ 0 → 0 < (Inner.inner ℂ (L.a p x v) v).re
  acts : ∀ x ∈ ball (0 : X.V) r, ∀ g : X.Stab p, Inside L.c p p g.val x ∧
    move L.c p p g.val x = L.ρ p g x
  exhausts : ∀ x ∈ ball (0 : X.V) r, ∀ y ∈ ball (0 : X.V) r, ∀ a,
    X.ends a = ((L.c p).e x,(L.c p).e y) →
    ∃ g : X.Stab p, X.sectionAt g.val ((L.c p).e y) = a

theorem shrink (p : X.U.C) : ∃ r, L.Small p r := by
  obtain ⟨S,hS,s⟩ := (L.normal p).smooth
  obtain ⟨U,hU,W,hW,hu⟩ := mem_nhds_prod_iff.mp (X.one_of_branches p)
  have t := param_tendsto L.c p
  have acts : ∀ᶠ z in 𝓝 (0 : X.V), ∀ g : X.Stab p,
      Inside L.c p p g.val z ∧ move L.c p p g.val z = L.ρ p g z :=
    eventually_all.mpr fun g => (around L.c p g).and (L.linear p g)
  have h := inter_mem ((L.c p).e.open_source.mem_nhds (L.c p).source)
    (inter_mem hS (inter_mem (L.normal p).symm (inter_mem (L.normal p).posdef
      (inter_mem acts (inter_mem (t hU) (t hW))))))
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  have h' := ball_subset_closedBall.trans hr'
  refine ⟨r,hr,fun _ e => (hr' e).1,s.mono (fun _ e => (h' e).2.1),
    fun _ e => (h' e).2.2.1,fun _ e => (h' e).2.2.2.1,
    fun _ e => (h' e).2.2.2.2.1,?_⟩
  intro x hx y hy
  exact hu (a:=((L.c p).e x,(L.c p).e y))
    ⟨(h' hx).2.2.2.2.2.1,(h' hy).2.2.2.2.2.2⟩

def radius (p : X.U.C) := (L.shrink p).choose

theorem small (p : X.U.C) : L.Small p (L.radius p) := (L.shrink p).choose_spec

end LeanK6.Divisibility.Algebraic.Presentation.LinearCharts
end
