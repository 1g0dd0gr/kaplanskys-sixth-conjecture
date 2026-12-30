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

public import LeanK6.Moduli.Stacks.Presentations.Lift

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

def group (p : X.U.C) : Subgroup (X.V ≃ₗᵢ[ℂ] X.V) := (L.ρ p).range

instance finite (p : X.U.C) : Finite (L.group p) :=
  (Set.finite_range (L.ρ p)).to_subtype

theorem on_disk (p : X.U.C) (g : X.Stab p) :
    L.Lift p p g.val (L.disk p) (L.ρ p g) where
  path := (convex_ball _ _).isPathConnected ⟨_,L.zero p⟩
  domain := Set.Subset.rfl
  inside z h := ((L.small p).acts z h g).1
  eq := fun z hz => ((L.small p).acts z hz g).2.symm
  range := by
    intro z hz
    simpa only [disk,mem_ball,dist_zero_right,LinearIsometryEquiv.norm_map] using hz

theorem isotropy (p : X.U.C) (x : X.V) (hx : x ∈ L.disk p) (y : X.V) (hy : y ∈ L.disk p)
    (f : L.chart p x ⟶ L.chart p y) : ∃ T : L.group p,
      ∃ D : Uniformization.Changes X.atlas (L.chart p) (L.chart p) (L.disk p) T.val,
        T.val y = x ∧ HEq (D.app y hy) f := by
  have hs := (X.raw_s f).trans (L.chart_on hx)
  have ht := (X.raw_t f).trans (L.chart_on hy)
  obtain ⟨g,hg⟩ := (L.small p).exhausts x hx y hy (X.raw f) (Prod.ext hs ht)
  have k := L.on_disk p g
  refine ⟨⟨L.ρ p g,g,rfl⟩,k.change,?_,k.identifies hy f hg⟩
  change L.ρ p g y = x
  rw [k.eq hy,move,localAction,Function.comp_apply,hg,hs,(L.c p).inverse (L.in_source hx)]

end LeanK6.Divisibility.Algebraic.Presentation.LinearCharts
end
