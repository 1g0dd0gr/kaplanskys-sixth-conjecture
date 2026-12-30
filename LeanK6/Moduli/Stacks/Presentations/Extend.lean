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

public import LeanK6.Moduli.Stacks.Presentations.Radii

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

def clip (p : X.U.C) (z : X.V) := (L.radius p / max (L.radius p) ‖z‖) • z

theorem clip_continuous (p : X.U.C) : Continuous (L.clip p) :=
  (continuous_const.div (continuous_const.max continuous_norm)
    (fun _ => ((L.small p).pos.trans_le (le_max_left _ _)).ne')).smul continuous_id

theorem clip_mem (p : X.U.C) (z : X.V) : L.clip p z ∈ closedBall (0 : X.V) (L.radius p) := by
  have h := (L.small p).pos
  have k : 0 < max (L.radius p) ‖z‖ := h.trans_le (le_max_left _ _)
  rw [mem_closedBall,dist_zero_right,clip,norm_smul,Real.norm_of_nonneg (div_pos h k).le]
  calc
    _ ≤ L.radius p / max (L.radius p) ‖z‖ * max (L.radius p) ‖z‖ :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (div_pos h k).le
    _ = _ := div_mul_cancel₀ _ k.ne'

theorem clip_eq {p : X.U.C} {z : X.V} (h : z ∈ ball (0 : X.V) (L.radius p)) :
    L.clip p z = z := by
  rw [mem_ball,dist_zero_right] at h
  rw [clip,max_eq_left h.le,div_self (L.small p).pos.ne',one_smul]

def chart (p : X.U.C) : C(X.V, X.Obj) where
  toFun z := X.point.symm ((L.c p).e (L.clip p z))
  continuous_toFun := X.point.symm.continuous.comp
    ((L.c p).e.continuousOn.comp_continuous (L.clip_continuous p)
      (fun z => (L.small p).domain (L.clip_mem p z)))

abbrev disk (p : X.U.C) := ball (0 : X.V) (L.radius p)

theorem zero (p : X.U.C) : 0 ∈ L.disk p := mem_ball_self (L.small p).pos

theorem in_source {p : X.U.C} {z : X.V} (h : z ∈ L.disk p) : z ∈ (L.c p).e.source :=
  (L.small p).domain (ball_subset_closedBall h)

theorem chart_on {p : X.U.C} {z : X.V} (h : z ∈ L.disk p) :
    X.point (L.chart p z) = (L.c p).e z := by
  change (L.c p).e (L.clip p z) = _
  rw [L.clip_eq h]

theorem centre (p : X.Obj) : L.chart (X.point p) 0 = p :=
  X.point.injective ((L.chart_on (L.zero (X.point p))).trans (L.c (X.point p)).centre)

theorem embedding (p : X.U.C) : IsOpenEmbedding ((L.disk p).domRestrict (L.chart p)) := by
  have h : L.disk p ⊆ (L.c p).e.source := fun _ hz => L.in_source hz
  have o := IsOpenEmbedding.inclusion h (isOpen_ball.preimage continuous_subtypeVal)
  have t := X.point.symm.isOpenEmbedding.comp ((L.c p).e.isOpenEmbedding_restrict.comp o)
  convert t using 1
  exact funext fun z => X.point.injective (L.chart_on z.property)

end LeanK6.Divisibility.Algebraic.Presentation.LinearCharts
end
