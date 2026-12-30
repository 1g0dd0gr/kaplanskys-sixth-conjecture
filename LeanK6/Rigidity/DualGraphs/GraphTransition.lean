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

public import LeanK6.Rigidity.DualGraphs.GraphRegularity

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

def transition (p : T.Parent P.val C.val) (t : ℂ) :=
  if R.pole ∈ P.val then P.property.coord R.pole t - p.offset t
  else 1 - P.property.coord R.pole t * p.offset t

theorem transition_analytic (p : T.Parent P.val C.val) : AnalyticAt ℂ (R.transition p) 0 := by
  have a := P.property.coord_analyticAt R.pole
  have b := p.offset_analyticAt 0
  unfold transition
  split
  · exact a.sub b
  exact analyticAt_const.sub (a.mul b)

theorem transition_ne (p : T.Parent P.val C.val) (n : R.pole ∉ C.val) :
    R.transition p 0 ≠ 0 := by
  rw [transition]
  split
  · rename_i h
    rw [P.property.coord_inside_zero h,p.offset_zero C.property]
    apply sub_ne_zero.mpr
    intro e
    exact n ((R.child p _).mp (by rw [R.inside h,e]))
  rename_i h
  simp [(P.property.reciprocal_extension h).2.1]

theorem displacement_shift (p : T.Parent P.val C.val) (a : J) (t : ℂ) :
    displacement C a t = displacement P a t - zoom P t * p.offset t := by
  rw [displacement,displacement,p.center_eq C.property,zoom]
  ring

theorem shift_in (p : T.Parent P.val C.val) (h : R.pole ∈ P.val) {t : ℂ} (q : Regular T t) :
    displacement C R.pole t = zoom P t * R.transition p t := by
  rw [displacement_shift p,transition,ite_eq_left h,coord_in q h,mul_sub,
    mul_div_cancel₀ _ (zoom_ne P q)]

theorem shift_out (p : T.Parent P.val C.val) (h : R.pole ∉ P.val) {t : ℂ} (q : Regular T t) :
    displacement C R.pole t = displacement P R.pole t * R.transition p t := by
  rw [displacement_shift p,transition,ite_eq_right h,coord_out h,mul_sub,mul_one,
    ← mul_assoc,mul_div_cancel₀ _ (away q h)]

theorem ratio_outside {x a b d u : ℂ} (ne : x ≠ 0) (an : a ≠ 0)
    (e : b = a*d) :
    (-x^2/a) / (-(x*u)^2/b) = d * (u^2)⁻¹ := by
  rw [div_div_div_comm,neg_div_neg_eq,mul_pow]
  rw [show x^2 / (x^2 * u^2) = (u^2)⁻¹ by
    rw [← div_div,div_self (pow_ne_zero 2 ne),one_div]]
  rw [div_div_eq_mul_div,e]
  field_simp

theorem ratio_inside {a b d u : ℂ} (an : a ≠ 0) (e : b = a*d) :
    a / (-(a*u)^2/b) = d * (-(u^2)⁻¹) := by
  rw [div_div_eq_mul_div,e,mul_pow,div_neg_eq_neg_div]
  field_simp

def unitChange (p : T.Parent P.val C.val) (t : ℂ) : ℂ :=
  if R.pole ∈ C.val then 1 else
    if R.pole ∈ P.val then -((R.transition p t)^2)⁻¹ else ((R.transition p t)^2)⁻¹

theorem unit_analytic (p : T.Parent P.val C.val) : AnalyticAt ℂ (R.unitChange p) 0 := by
  unfold unitChange
  split
  · exact analyticAt_const
  rename_i n
  have a := ((R.transition_analytic p).pow 2).inv (pow_ne_zero 2 (R.transition_ne p n))
  split
  · exact a.neg
  exact a

theorem unit_ne (p : T.Parent P.val C.val) : R.unitChange p 0 ≠ 0 := by
  by_cases n : R.pole ∈ C.val
  · simp [unitChange,n]
  have e := R.transition_ne p n
  by_cases h : R.pole ∈ P.val <;> simp [unitChange,n,h,e]

theorem zoom_factor (p : T.Parent P.val C.val) (t : ℂ) :
    zoom C t = zoom P t * t ^ T.contact C.val := by
  rw [zoom,zoom,contact,p.parent_eq,← pow_add,Nat.add_sub_of_le (p.depth_lt C.property).le]

variable (gl : SphericalChart.StableWitness.Gluing T) (s : T.Seam)

theorem gain_ratio {t : ℂ} (q : Regular T t) :
    R.gain (R.high gl s) t / R.gain (R.low gl s) t =
      t ^ T.contact s.val * R.unitChange (link gl s) t := by
  let C := inner gl s
  let P := outer gl s
  have p : T.Parent P.val C.val := link gl s
  have d := zoom_factor p t
  change R.gain (if R.pole ∈ C.val then C else P) t /
    R.gain (if R.pole ∈ C.val then P else C) t =
    t ^ T.contact C.val * R.unitChange p t
  by_cases n : R.pole ∈ C.val
  · rw [ite_eq_left n,ite_eq_left n,gain,gain,ite_eq_left n,ite_eq_left (p.subset n),
      unitChange,ite_eq_left n,mul_one,d,mul_div_cancel_left₀ _ (zoom_ne P q)]
  rw [ite_eq_right n,ite_eq_right n,gain,gain,ite_eq_right n,
    unitChange,ite_eq_right n]
  by_cases h : R.pole ∈ P.val
  · rw [ite_eq_left h,ite_eq_left h,R.shift_in p h q]
    exact ratio_inside (zoom_ne P q) d
  rw [ite_eq_right h,ite_eq_right h,R.shift_out p h q]
  exact ratio_outside (away q h) (zoom_ne P q) d

end PoleChart

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
