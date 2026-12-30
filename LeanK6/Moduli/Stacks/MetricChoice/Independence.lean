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

public import LeanK6.Moduli.Stacks.MetricChoice.Analytic
public import LeanK6.Moduli.Stacks.MetricChoice.Canonical
public import LeanK6.Moduli.Stacks.Presentations.ClosedHermitianForm

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000

namespace LeanK6.Divisibility.Algebraic.ClosedHermitianForm
open CategoryTheory Topology Set Filter Metric
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal

open Uniformization
variable {X : Presentation} (k l m : ClosedHermitianForm X) (x : X.atlas.Orb)

theorem compare : k.normal.Analytic l.normal (𝟭 X.atlas.Orb) :=
  k.analytic.compare l.analytic

def rechart : k.normal.Rechart l.normal x := k.analytic.rechart l.analytic x

def tangent : k.normal.E ≃L[ℂ] l.normal.E :=
  (k.rechart l x).tangentEquiv (l.rechart k x)

theorem tangent_eq {φ : k.normal.E → l.normal.E} (h : φ 0 = 0)
    (s : ContDiffAt ℂ ∞ φ 0)
    (e : ∀ᶠ z in 𝓝 0, k.normal.coord x z = l.normal.coord x (φ z)) :
    (k.tangent l x).toContinuousLinearMap = fderiv ℂ φ 0 :=
  (k.rechart l x).tangent_eq ⟨φ,h,s,e⟩

theorem tangent_id : k.tangent k x = ContinuousLinearEquiv.refl ℂ k.normal.E :=
  ContinuousLinearEquiv.ext <| funext fun v => DFunLike.congr_fun ((k.rechart k x).tangent_id) v

theorem tangent_trans : k.tangent m x = (k.tangent l x).trans (l.tangent m x) :=
  ContinuousLinearEquiv.ext <| funext fun v => DFunLike.congr_fun
    ((k.rechart l x).tangent_trans (l.rechart m x) (k.rechart m x)) v

variable (E : LocalSystem X.atlas.Orb) (ss : E.Semisimple) (a : E.H)

theorem lift_eq :
    k.normal.canonical.lift E ss a = l.normal.canonical.lift E ss a :=
  Normal.canonical_eq_of_analytic_id (k.compare l) E ss a

theorem omega_change (v : k.normal.E) :
    k.normal.omega E ss a x v = l.normal.omega E ss a x (k.tangent l x v) :=
  Normal.omega_rechart_of_analytic_id (k.compare l) E ss a (k.rechart l x) v

theorem omega_of_coords {φ : k.normal.E → l.normal.E} (h : φ 0 = 0)
    (s : ContDiffAt ℂ ∞ φ 0)
    (e : ∀ᶠ z in 𝓝 0, k.normal.coord x z = l.normal.coord x (φ z)) (v : k.normal.E) :
    k.normal.omega E ss a x v = l.normal.omega E ss a x (fderiv ℂ φ 0 v) :=
  Normal.omega_rechart_of_analytic_id (k.compare l) E ss a ⟨φ,h,s,e⟩ v

theorem omega_branch (b : Normal.Branch k.normal l.normal (𝟭 X.atlas.Orb) x)
    (v : k.normal.E) :
    k.normal.omega E ss a x v =
      E.T b.arrow (l.normal.omega E ss a b.point (b.tangent v)) :=
  Normal.omega_branch_of_analytic_id (k.compare l) E ss a b v

theorem chart_form {p q : X.atlas.Obj} {z : k.normal.E}
    (f : Change X.atlas (k.normal.c p) (l.normal.c q) z)
    (n : f.φ z ∈ ball 0 (l.normal.r q)) (v : k.normal.E) :
    (chart (A:=X.atlas) (k.normal.c p)).form E (k.normal.canonical.lift E ss a) z v =
      E.T (X.atlas.jump f.base) ((chart (A:=X.atlas) (l.normal.c q)).form E
        (l.normal.canonical.lift E ss a) (f.φ z) (f.tangent v)) :=
  Normal.chart_form_of_analytic_id (k.compare l) E ss a f n v

end LeanK6.Divisibility.Algebraic.ClosedHermitianForm
end

