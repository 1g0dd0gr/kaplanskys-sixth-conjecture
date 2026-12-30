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

public import LeanK6.Rigidity.DualGraphs.GraphAtlas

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

open LeanK6.PeriodMaps.Spheres

theorem split_ne (f : R.tree.Fork (R.region B) i j) :
    R.screen B j 0 - R.screen B i 0 ≠ 0 := by
  rw [← R.point,← R.point]
  exact sub_ne_zero.mpr f.split.symm

theorem value_analytic {U : Finset (Fin m)} (f : R.tree.Fork U i j) (h : k ∈ U) :
    AnalyticAt ℂ (fun t => value ((R.curve t).coords i k j)) 0 := by
  obtain ⟨B,e⟩ := R.vertices.surjective ⟨U,f.vertex⟩
  have g : R.region B = U := congrArg Subtype.val e
  subst U
  have a := ((R.analytic h).sub (R.analytic f.left)).div
    ((R.analytic f.right).sub (R.analytic f.left)) (R.split_ne f)
  refine a.congr ?_
  filter_upwards [eventually_nhdsWithin_iff.mp (regular T)] with t ht
  change (R.screen B k t - R.screen B i t) / (R.screen B j t - R.screen B i t) =
    value ((R.curve t).coords i k j)
  by_cases n : t = 0
  · rw [n,R.curve_zero]
    change _ = value (R.tree.coord i k j)
    rw [f.finite h,value_coe,Moduli.normalize,R.point,R.point,R.point]
  have q := ht n
  rw [R.curve_ratios q,ratios,value_coe,R.difference f.left h q,
    R.difference f.left f.right q,mul_div_mul_left _ _ (R.gain_ne B q)]
  rfl

theorem shape_analytic : AnalyticAt ℂ (fun t => (R.parameters 1 t).1) 0 := by
  refine (AnalyticAt.pi (f := fun s : R.tree.Free => fun t =>
    (R.tree.recover (R.curve t)).1 s) ?_).congr ?_
  · intro s
    exact R.value_analytic (Tree.anchors s.1) s.2.property.1.1
  exact (R.parameters_base 1).mono fun _ e => e.symm

theorem lengths_analytic : AnalyticAt ℂ (fun t => (R.parameters 1 t).2) 0 := by
  refine (AnalyticAt.pi (f := fun V : R.tree.Node => fun t =>
    R.tree.normals (R.curve t) V) ?_).congr ?_
  · intro V
    exact R.value_analytic (Tree.axis V).above ((R.tree.parent_above V).1 (Tree.axis V).below.right)
  filter_upwards [R.parameters_power 1] with t h
  funext V
  exact (h V).symm.trans (pow_one _)

theorem chart_analytic : AnalyticAt ℂ (R.parameters 1) 0 :=
  R.shape_analytic.prod R.lengths_analytic

def scalar (V : R.tree.Node) (t : ℂ) := (R.parameters 1 t).2 V

theorem scalar_analytic (V : R.tree.Node) : AnalyticAt ℂ (R.scalar V) 0 := by
  let f := ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : R.tree.Node => ℂ) V
  exact (f.analyticAt _).comp (analyticAt_snd.comp R.chart_analytic)

theorem scalar_zero (V : R.tree.Node) : R.scalar V 0 = 0 := by
  rw [scalar,R.zero]
  rfl

end PoleChart

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
