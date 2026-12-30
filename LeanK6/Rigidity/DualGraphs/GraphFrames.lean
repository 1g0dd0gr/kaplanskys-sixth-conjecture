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

public import LeanK6.Rigidity.DualGraphs.GraphDifferential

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

def correction (B : T.Component) (a : J) (t : ℂ) :=
  if R.pole ∈ B.val then -((B.property.coord a t - B.property.coord R.pole t)^2)⁻¹
  else ((1 - B.property.coord a t * B.property.coord R.pole t)^2)⁻¹

theorem correction_analytic (hi : a ∈ B.val) (n : R.reading B a ≠ R.reading B R.pole) :
    AnalyticAt ℂ (R.correction B a) 0 ∧ R.correction B a 0 ≠ 0 := by
  have x := B.property.coord_analyticAt a
  have y := B.property.coord_analyticAt R.pole
  by_cases h : R.pole ∈ B.val
  · have u := sub_ne_zero.mpr ((R.reading_eq hi h).not.mp n)
    have d := ((x.sub y).pow 2).inv (pow_ne_zero 2 u)
    unfold correction
    simp only [ite_eq_left h]
    exact ⟨d.neg,neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 u))⟩
  have u : 1 - B.property.coord a 0 * B.property.coord R.pole 0 ≠ 0 := by
    simp [(B.property.reciprocal_extension h).2.1]
  have d := ((analyticAt_const.sub (x.mul y)).pow 2).inv (pow_ne_zero 2 u)
  unfold correction
  simp only [ite_eq_right h]
  exact ⟨d,inv_ne_zero (pow_ne_zero 2 u)⟩

theorem correction_eq {t : ℂ} (q : Regular T t) (hi : a ∈ B.val) (n : a ≠ R.pole) :
    R.correction B a t * (z a t - z R.pole t)^2 = -(R.gain B t) * zoom B t := by
  have e : z a t - z R.pole t = displacement B a t - displacement B R.pole t := by
    rw [displacement,displacement,sub_sub_sub_cancel_right]
  have d : z a t - z R.pole t ≠ 0 := sub_ne_zero.mpr (q.inj.ne n)
  have u := zoom_ne B q
  rw [correction,gain]
  by_cases h : R.pole ∈ B.val
  · rw [ite_eq_left h,ite_eq_left h,coord_in q hi,coord_in q h,← sub_div,← e]
    field_simp
  rw [ite_eq_right h,ite_eq_right h,coord_in q hi,coord_out h]
  have w := away q h
  have eq : 1 - displacement B a t / zoom B t * (zoom B t / displacement B R.pole t) =
      -(z a t - z R.pole t) / displacement B R.pole t := by
    rw [e]
    field_simp
    ring
  rw [eq]
  field_simp

variable (gl : SphericalChart.StableWitness.Gluing T)

def localWidth (a : J) : ℂ → ℂ :=
  R.distance (R.carrier gl a) (R.basis a).a (R.basis a).b

theorem localWidth_analytic (a : J) : AnalyticAt ℂ (R.localWidth gl a) 0 :=
  R.distance_analytic (R.basis_fork gl a)

theorem localWidth_ne (a : J) : R.localWidth gl a 0 ≠ 0 :=
  R.split_ne (R.basis_fork gl a)

theorem localWidth_eq (a : J) {t : ℂ} (q : Regular T t) :
    R.localWidth gl a t = R.gain (R.carrier gl a) t * R.basisLength a t :=
  R.difference (R.basis_fork gl a).left (R.basis_fork gl a).right q

def tangentUnit (a : J) (t : ℂ) :=
  if a = R.pole then R.localWidth gl a t
  else R.correction (R.carrier gl a) a t / R.localWidth gl a t

theorem tangent_regular (a : J) :
    AnalyticAt ℂ (R.tangentUnit gl a) 0 ∧ R.tangentUnit gl a 0 ≠ 0 := by
  have w := R.localWidth_analytic gl a
  have n := R.localWidth_ne gl a
  unfold tangentUnit
  by_cases h : a = R.pole
  · simp only [ite_eq_left h]
    exact ⟨w,n⟩
  have f := R.correction_analytic (R.carrier_mem gl a) (R.distinct gl _ _ (Ne.symm h)).symm
  simp only [ite_eq_right h]
  exact ⟨f.1.div w n,div_ne_zero f.2 n⟩

theorem tangent_change (v : J → ℂ → ℂ) (a : J) {t : ℂ} (q : Regular T t) :
    R.tangent v a t =
      v a t / zoom (R.carrier gl a) t * R.tangentUnit gl a t := by
  have n := zoom_ne (R.carrier gl a) q
  rw [tangentUnit,R.localWidth_eq gl a q]
  by_cases h : a = R.pole
  · subst a
    rw [ite_eq_left rfl,R.tangent_pole,gain,ite_eq_left (R.carrier_mem gl R.pole)]
    field_simp
  rw [ite_eq_right h,R.tangent_finite v q h]
  have g := R.gain_ne (R.carrier gl a) q
  have w := R.length_ne a q
  have d : z a t - z R.pole t ≠ 0 := sub_ne_zero.mpr (q.inj.ne h)
  have e := R.correction_eq q (R.carrier_mem gl a) h
  field_simp
  linear_combination -v a t * e

end PoleChart

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
