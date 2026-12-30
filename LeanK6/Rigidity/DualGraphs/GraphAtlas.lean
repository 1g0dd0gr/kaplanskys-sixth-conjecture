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

public import LeanK6.Rigidity.DualGraphs.GraphRatios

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

def center (r : ℕ) [NeZero r] : Stable m r := (R.tree.exists_stable r).choose

theorem center_coords (r : ℕ) [NeZero r] : Moduli.project (R.center r) = R.tree.coord :=
  (R.tree.exists_stable r).choose_spec

def atlas (r : ℕ) [NeZero r] : Moduli.Chart R.tree (R.center r) :=
  (Moduli.chart_exists (R.center_coords r)).some

theorem center_curve (r : ℕ) [NeZero r] : Moduli.forget (R.center r) = R.tree.classOf :=
  Curves.injective ((Moduli.coords_forget _).trans (R.center_coords r))

variable (r : ℕ) [NeZero r]

def lift (t : ℂ) : (R.atlas r).U :=
  if h : t ≠ 0 ∧ R.curve t ∈ (R.atlas r).base then
    ⟨h.2.choose,h.2.choose_spec.1⟩ else ⟨R.center r,(R.atlas r).center⟩

theorem lift_zero : R.lift r 0 = ⟨R.center r,(R.atlas r).center⟩ :=
  dite_eq_right (fun e => e.1 rfl)

theorem lift_germ : ∀ᶠ t in 𝓝 (0 : ℂ), Moduli.forget (R.lift r t).val = R.curve t := by
  have covered : ∀ᶠ t in 𝓝[≠] (0 : ℂ), R.curve t ∈ (R.atlas r).base :=
    R.specialize.eventually ((R.atlas r).base_open.mem_nhds (R.atlas r).base_center)
  filter_upwards [eventually_nhdsWithin_iff.mp covered] with t ht
  by_cases n : t = 0
  · rw [n,R.lift_zero,R.curve_zero]
    exact R.center_curve r
  have h : t ≠ 0 ∧ R.curve t ∈ (R.atlas r).base := ⟨n,ht n⟩
  rw [lift,dite_eq_left h]
  exact h.2.choose_spec.2

def parameters (t : ℂ) : R.tree.Data := ((R.atlas r).param R.length (R.lift r t)).val

theorem zero : R.parameters r 0 = Moduli.Chart.origin R.tree := by
  rw [parameters,R.lift_zero,(R.atlas r).param_center]

theorem parameters_base :
    ∀ᶠ t in 𝓝 (0 : ℂ), (R.parameters r t).1 = (R.tree.recover (R.curve t)).1 := by
  filter_upwards [R.lift_germ r] with t h
  rw [parameters,Moduli.Chart.param_first,h]

theorem parameters_power :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ V : R.tree.Node,
      ((R.parameters r t).2 V)^r = R.tree.normals (R.curve t) V := by
  filter_upwards [R.lift_germ r] with t h
  intro V
  rw [parameters,Moduli.Chart.param_power,h]

theorem smoothing_read (V : R.tree.Node) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ((R.parameters r t).2 V)^r =
        Moduli.normalize (R.affine t) (Tree.axis V).i (Tree.axis V).j (Tree.axis V).k := by
  filter_upwards [(R.parameters_power r).filter_mono nhdsWithin_le_nhds,regular T] with t e h
  rw [e,Moduli.Tree.normals,Moduli.Tree.Axis.normal,R.curve_ratios h,ratios,value_coe]

end PoleChart

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
