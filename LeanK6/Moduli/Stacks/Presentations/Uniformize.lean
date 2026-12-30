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

public import LeanK6.Moduli.Stacks.Presentations.Inertia
public import LeanK6.Moduli.Stacks.StackMaps.Analytic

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

set_option synthInstance.maxSize 7000
set_option maxHeartbeats 1500000

def uniformize : Uniformization.Normal X.atlas where
  E := X.V
  c p := L.chart (X.point p)
  r p := L.radius (X.point p)
  a p := L.a (X.point p)
  pos p := (L.small _).pos
  centre := L.centre
  embedding p := L.embedding (X.point p)
  group p := L.group (X.point p)
  finite p := L.finite _
  inertia p := X.finiteArrows p p
  isotropy p := L.isotropy (X.point p)
  smooth p := (L.small _).smooth
  symm p := (L.small _).symm
  posdef p := (L.small _).posdef
  one p := (L.normal _).one
  flat p := (L.normal _).flat
  change := by
    intro p q x hx y hy f
    obtain ⟨N,h,k,o,hx',eq⟩ :=
      L.near_arrow (p:=X.point p) (q:=X.point q) hx hy f
    exact ⟨_,N,h,k.change,hx',eq,o,k.domain,k.hol,k.range,
      fun z hz => L.compatible _ _ _ z (k.inside z hz)⟩
  separated := X.closed
  compact := X.compact

theorem analytic : Analytic X L.uniformize where
  forward p := by
    let x := X.point p
    refine ((L.c x).analytic (L.c x).source).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (L.zero x)] with z hz
    exact congrArg Subtype.val (L.chart_on hz)
  inverse p := by
    let x := X.point p
    let u := L.c x
    refine ⟨u.coord,u.coord_smooth _ u.target,u.coord_centre,?_⟩
    have t := (u.e.symm.continuousAt u.target).tendsto
    rw [u.coord_eq _ u.target,u.coord_centre] at t
    have v : Tendsto X.point (𝓝 p) (𝓝 x) := X.point.continuous.tendsto p
    filter_upwards [v (u.e.open_target.mem_nhds u.target),
      (t.comp v) (isOpen_ball.mem_nhds (L.zero x))] with q hq hz
    change u.e.symm (X.point q) ∈ L.disk x at hz
    rw [u.coord_eq (X.point q) hq] at hz
    exact X.point.injective ((L.chart_on hz).trans (u.recover (p:=X.point q) hq))

end LeanK6.Divisibility.Algebraic.Presentation.LinearCharts
end
