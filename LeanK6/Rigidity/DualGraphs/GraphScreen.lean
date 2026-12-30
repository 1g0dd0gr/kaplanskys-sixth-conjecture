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

public import LeanK6.Rigidity.DualGraphs.GraphValence

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 190000

namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
open Filter Set Metric Topology
open scoped Classical OnePoint BigOperators Topology
open LeanK6.Divisibility Moduli
variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} {T : ExpansionData z} {m : ℕ}

namespace PoleChart
variable (R : PoleChart T m) {B C P : T.Component} {i j k : Fin m} {a b d : J}

def screen (B : T.Component) (i : Fin m) (t : ℂ) : ℂ :=
  if R.label i ∈ B.val ∧ R.pole ∈ B.val then
    (B.property.coord (R.label i) t - B.property.coord R.pole t)⁻¹
  else B.property.coord (R.label i) t /
    (1 - B.property.coord (R.label i) t * B.property.coord R.pole t)

theorem inside_of_pole_outside (no : R.pole ∉ B.val) (hi : i ∈ R.region B) :
    R.label i ∈ B.val := by
  by_contra n
  exact R.mem.mp hi ((R.outside n).trans (R.outside no).symm)

theorem coord_ne (hi : i ∈ R.region B) (a : R.label i ∈ B.val) (b : R.pole ∈ B.val) :
    B.property.coord (R.label i) 0 - B.property.coord R.pole 0 ≠ 0 :=
  sub_ne_zero.mpr (fun e => R.mem.mp hi ((R.reading_eq a b).mpr e))

theorem analytic (hi : i ∈ R.region B) : AnalyticAt ℂ (R.screen B i) 0 := by
  have u := B.property.coord_analyticAt (R.label i)
  have w := B.property.coord_analyticAt R.pole
  unfold screen
  by_cases h : R.label i ∈ B.val ∧ R.pole ∈ B.val
  · simp only [ite_eq_left h]
    exact (u.sub w).inv (R.coord_ne hi h.1 h.2)
  simp only [ite_eq_right h]
  refine u.div (analyticAt_const.sub (u.mul w)) ?_
  rcases not_and_or.mp h with a|b
  · simp [(B.property.reciprocal_extension a).2.1]
  simp [(B.property.reciprocal_extension b).2.1]

theorem screen_far (h : R.pole ∉ B.val) (i : Fin m) :
    R.screen B i 0 = B.property.coord (R.label i) 0 := by
  simp [screen,h,(B.property.reciprocal_extension h).2.1]

theorem screen_at_infty (h : R.label i ∉ B.val) : R.screen B i 0 = 0 := by
  simp [screen,h,(B.property.reciprocal_extension h).2.1]

theorem screen_nonzero (hi : i ∈ R.region B) (a : R.label i ∈ B.val) (b : R.pole ∈ B.val) :
    R.screen B i 0 ≠ 0 := by
  rw [screen,ite_eq_left ⟨a,b⟩]
  exact inv_ne_zero (R.coord_ne hi a b)

theorem screen_eq (hi : i ∈ R.region B) (hj : j ∈ R.region B) :
    R.screen B i 0 = R.screen B j 0 ↔ R.reading B (R.label i) = R.reading B (R.label j) := by
  by_cases p : R.pole ∈ B.val
  · by_cases a : R.label i ∈ B.val
    · by_cases b : R.label j ∈ B.val
      · rw [screen,screen,ite_eq_left ⟨a,p⟩,ite_eq_left ⟨b,p⟩,inv_inj,
          sub_left_inj,R.reading_eq a b]
      rw [R.screen_at_infty b,R.outside b]
      exact iff_of_false (R.screen_nonzero hi a p) (R.finite a)
    by_cases b : R.label j ∈ B.val
    · rw [R.screen_at_infty a,R.outside a]
      exact iff_of_false (R.screen_nonzero hj b p).symm (R.finite b).symm
    rw [R.screen_at_infty a,R.screen_at_infty b,R.outside a,R.outside b]
    simp
  rw [R.screen_far p,R.screen_far p,R.reading_eq (R.inside_of_pole_outside p hi)
    (R.inside_of_pole_outside p hj)]

theorem point_neq (hi : i ∈ R.region B) (hj : j ∈ R.region B)
    (h : R.reading B (R.label i) ≠ R.reading B (R.label j)) :
    R.screen B i 0 ≠ R.screen B j 0 := fun e => h ((R.screen_eq hi hj).mp e)

end PoleChart

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
