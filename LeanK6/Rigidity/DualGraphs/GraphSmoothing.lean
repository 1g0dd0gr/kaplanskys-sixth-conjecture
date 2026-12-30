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

public import LeanK6.Rigidity.DualGraphs.GraphTransition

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

variable (gl : SphericalChart.StableWitness.Gluing T) (s : T.Seam)

def axis := Tree.axis (R.nodes gl s)

theorem lower_pair : R.tree.Fork (R.region (R.low gl s)) (R.axis gl s).i (R.axis gl s).j :=
  (R.axis gl s).below

theorem upper_pair : R.tree.Fork (R.region (R.high gl s)) (R.axis gl s).i (R.axis gl s).k := by
  have e := (R.axis gl s).above
  change R.tree.Fork (R.tree.parent (R.node gl s)).val (R.axis gl s).i (R.axis gl s).k at e
  rw [R.parent] at e
  exact e

def distance (B : T.Component) (i j : Fin m) (t : ℂ) :=
  R.screen B j t - R.screen B i t

theorem distance_analytic (h : R.tree.Fork (R.region B) i j) :
    AnalyticAt ℂ (R.distance B i j) 0 :=
  (R.analytic h.right).sub (R.analytic h.left)

def seamUnit (t : ℂ) :=
  let D := R.axis gl s
  R.unitChange (link gl s) t *
    (R.distance (R.low gl s) D.i D.j t / R.distance (R.high gl s) D.i D.k t)

theorem seamUnit_analytic : AnalyticAt ℂ (R.seamUnit gl s) 0 :=
  (R.unit_analytic (link gl s)).mul
    ((R.distance_analytic (R.lower_pair gl s)).div
      (R.distance_analytic (R.upper_pair gl s)) (R.split_ne (R.upper_pair gl s)))

theorem seamUnit_ne : R.seamUnit gl s 0 ≠ 0 :=
  mul_ne_zero (R.unit_ne (link gl s))
    (div_ne_zero (R.split_ne (R.lower_pair gl s)) (R.split_ne (R.upper_pair gl s)))

theorem normalize_difference {t : ℂ} (h : Regular T t) :
    Moduli.normalize (R.affine t) (R.axis gl s).i (R.axis gl s).j (R.axis gl s).k =
      t ^ T.contact s.val * R.seamUnit gl s t := by
  have l := R.lower_pair gl s
  have u := R.upper_pair gl s
  have n := R.gain_ne (R.low gl s) h
  have m := R.gain_ne (R.high gl s) h
  dsimp only [seamUnit,distance,Moduli.normalize]
  rw [← mul_assoc,← R.gain_ratio gl s h,R.difference l.left l.right h,
    R.difference u.left u.right h]
  rw [mul_div_mul_comm,← mul_assoc,div_mul_div_cancel₀ n,div_self m,one_mul]

variable {v : J → ℂ → ℂ} {L : Mark.FrameLaurent v}
    (M : T.StableLimit R.anchor L)

include M in
theorem node_change :
    ∀ᶠ t in 𝓝 (0 : ℂ), R.scalar (R.nodes gl s) t = plumbingScalar gl s t * R.seamUnit gl s t := by
  have inner := R.smoothing_read 1 (R.nodes gl s)
  filter_upwards [eventually_nhdsWithin_iff.mp inner,
    eventually_nhdsWithin_iff.mp (regular T)] with t e h
  rw [M.plumbing_eq gl s t]
  by_cases n : t = 0
  · rw [n,R.scalar_zero,zero_pow (contact_positive gl s.property).ne',zero_mul]
  have q := e n
  rw [pow_one] at q
  exact q.trans (R.normalize_difference gl s (h n))

def nodeOrder : ℕ := analyticOrderNatAt (R.scalar (R.nodes gl s)) 0

include M in
theorem node_order : R.nodeOrder gl = smoothingOrder gl := by
  funext C
  have a := R.scalar_analytic (R.nodes gl C)
  have e : analyticOrderAt (R.scalar (R.nodes gl C)) 0 = (smoothingOrder gl C : ℕ∞) := by
    apply a.analyticOrderAt_eq_natCast.mpr
    refine ⟨R.seamUnit gl C,R.seamUnit_analytic gl C,R.seamUnit_ne gl C,?_⟩
    filter_upwards [R.node_change gl C M] with t h
    rw [h,M.plumbing_eq gl C t,M.plumbing_order gl,sub_zero,smul_eq_mul]
  rw [nodeOrder,analyticOrderNatAt,e]
  simp

end PoleChart

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
