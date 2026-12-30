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

public import LeanK6.Moduli.Stacks.EtaleCharts.Frame

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanK6.Divisibility.Algebraic
open Set Filter Topology
open scoped ContDiff

namespace Frame

variable {X : Affine} {n : ℕ} {x : X.C} (d : Frame X n x)

def implicitFunction : OpenPartialHomeomorph (X.I → ℂ) (CoordSpace n × (d.eqs.K → ℂ)) :=
  d.full_regular.contDiffAt.toOpenPartialHomeomorph d.full d.derivative (by simp)

theorem on_source : x.val ∈ d.implicitFunction.source :=
  d.full_regular.contDiffAt.mem_toOpenPartialHomeomorph_source d.derivative (by simp)

theorem on_target : ((0,0) : CoordSpace n × (d.eqs.K → ℂ)) ∈ d.implicitFunction.target :=
  by rw [← d.full_centre]; exact d.implicitFunction.map_source d.on_source

def implicitParam (z : CoordSpace n) : X.I → ℂ :=
  d.implicitFunction.symm (z,0)

theorem implicit_zero : d.implicitParam 0 = x.val := by
  rw [implicitParam,← d.full_centre]
  exact d.implicitFunction.left_inv d.on_source

theorem implicit_analytic : ContDiffAt ℂ ω d.implicitParam 0 := by
  have h : ContDiffAt ℂ ω d.implicitFunction.symm (d.full x.val) :=
    d.full_regular.contDiffAt.to_localInverse d.derivative (by simp)
  rw [d.full_centre] at h
  exact h.comp (f:=fun z => (z,0)) 0 (contDiffAt_id.prodMk contDiffAt_const)

def domain : Set (CoordSpace n) :=
  interior {z | (z,0) ∈ d.implicitFunction.target ∧
    PolynomialData.value d.eqs.den (d.implicitParam z) ≠ 0 ∧
    ContDiffAt ℂ ω d.implicitParam z}

theorem domain_zero : 0 ∈ d.domain := by
  have t : Continuous (fun z : CoordSpace n => (z,(0 : d.eqs.K → ℂ))) :=
    continuous_id.prodMk continuous_const
  have h := (PolynomialData.smooth (d:=ω) d.eqs.den).continuous.continuousAt.comp
    d.implicit_analytic.continuousAt
  have e : PolynomialData.value d.eqs.den (d.implicitParam 0) ≠ 0 :=
    by rw [d.implicit_zero]; exact d.eqs.nonzero
  apply mem_interior_iff_mem_nhds.mpr
  exact (t.continuousAt.eventually (d.implicitFunction.open_target.eventually_mem d.on_target)).and
    ((h.eventually_ne e).and (d.implicit_analytic.eventually (by simp)))

theorem valid {z : CoordSpace n} (hz : z ∈ d.domain) :
    (z,0) ∈ d.implicitFunction.target ∧
    PolynomialData.value d.eqs.den (d.implicitParam z) ≠ 0 ∧
    ContDiffAt ℂ ω d.implicitParam z :=
  interior_subset hz

theorem solved {z : CoordSpace n} (hz : z ∈ d.domain) :
    d.full (d.implicitParam z) = (z,0) :=
  d.implicitFunction.right_inv (d.valid hz).1

theorem solved_locus {z : CoordSpace n} (hz : z ∈ d.domain) :
    d.implicitParam z ∈ X.locus ℂ :=
  d.eqs.locus (d.valid hz).2.1 (congrArg Prod.snd (d.solved hz))

open scoped Classical

def param (z : CoordSpace n) : X.C :=
  if h : z ∈ d.domain then ⟨d.implicitParam z,d.solved_locus h⟩ else x

theorem param_eq {z : CoordSpace n} (hz : z ∈ d.domain) :
    (d.param z).val = d.implicitParam z := by
  rw [param,dite_eq_left hz]

theorem param_smooth : ContDiffOn ℂ ∞ (fun z => (d.param z).val) d.domain := by
  have h : ContDiffOn ℂ ∞ d.implicitParam d.domain := fun _ hz =>
    ((d.valid hz).2.2.of_le le_top).contDiffWithinAt
  exact h.congr fun _ hz => d.param_eq hz

theorem param_left {z : CoordSpace n} (hz : z ∈ d.domain) :
    d.coord (d.param z).val = z := by
  rw [d.param_eq hz]
  exact congrArg Prod.fst (d.solved hz)

def sheet : Set X.C :=
  {y | y.val ∈ d.implicitFunction.source ∧ d.coord y.val ∈ d.domain}

theorem param_mem {z : CoordSpace n} (hz : z ∈ d.domain) :
    d.param z ∈ d.sheet := by
  refine ⟨?_,(d.param_left hz).symm ▸ hz⟩
  rw [d.param_eq hz]
  exact d.implicitFunction.map_target (d.valid hz).1

theorem param_right {y : X.C} (hy : y ∈ d.sheet) : d.param (d.coord y.val) = y := by
  apply Subtype.ext
  rw [d.param_eq hy.2,implicitParam,← d.eqs.system_zero y]
  exact d.implicitFunction.left_inv hy.1

def branch : OpenPartialHomeomorph (CoordSpace n) X.C where
  toFun := d.param
  invFun u := d.coord u.val
  source := d.domain
  target := d.sheet
  map_source' := fun _ hz => d.param_mem hz
  map_target' := fun _ hy => hy.2
  left_inv' := fun _ hz => d.param_left hz
  right_inv' := fun _ hy => d.param_right hy
  continuousOn_toFun := IsInducing.subtypeVal.continuousOn_iff.mpr d.param_smooth.continuousOn
  continuousOn_invFun := (d.regular.continuous.comp continuous_subtypeVal).continuousOn
  open_source := isOpen_interior
  open_target := (d.implicitFunction.open_source.preimage continuous_subtypeVal).inter
    (isOpen_interior.preimage (d.regular.continuous.comp continuous_subtypeVal))

def chart : LocalChart X n x where
  e := d.branch
  source := d.domain_zero
  centre := Subtype.ext ((d.param_eq d.domain_zero).trans d.implicit_zero)
  smooth := d.param_smooth
  coord := d.coord
  coord_smooth _ _ := (d.regular.of_le le_top).contDiffAt
  coord_eq _ _ := rfl

end Frame

def Smooth.chart {X : Affine} {n : ℕ} (h : Smooth X n) (x : X.C) : LocalChart X n x :=
  (h.frame x).chart

end LeanK6.Divisibility.Algebraic
end
