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

public import LeanK6.Moduli.Stacks.MetricChoice.Independence
public import LeanK6.Moduli.Stacks.EtaleCharts.Differential

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000

namespace LeanK6.Divisibility.Algebraic.ClosedHermitianForm
open Topology Filter Metric Orbifold
open scoped ContDiff
attribute [local instance] InnerProductSpace.complexToReal

variable {P : Presentation} (k l : ClosedHermitianForm P) (p : P.Obj)

theorem tangentEquiv_change (v : P.V) :
    k.tangentEquiv p v = l.tangentEquiv p (k.tangent l (P.atlas.vertex p) v) := by
  let f := k.rechart l (P.atlas.vertex p)
  let q := P.point p
  have c : (fun z : P.V => ((k.charts.c q).e z).val) =ᶠ[𝓝 0]
      (fun z : P.V => ((l.charts.c q).e z).val) ∘ f.φ := by
    filter_upwards [f.coords,isOpen_ball.mem_nhds (k.charts.zero q),
      f.tends.eventually (isOpen_ball.mem_nhds (l.charts.zero q))] with z hz hk hl
    exact congrArg Subtype.val ((k.charts.chart_on hk).symm.trans
      ((congrArg P.point hz).trans (l.charts.chart_on hl)))
  have e := fderiv_comp (𝕜 := ℂ) (f := f.φ) (g := fun z => ((l.charts.c q).e z).val) 0
    (by
      rw [f.centre]
      exact ((l.charts.c q).analytic (l.charts.c q).source).differentiableAt (by simp))
    (f.hol.differentiableAt (by simp))
  rw [f.centre] at e
  exact Subtype.ext (DFunLike.congr_fun ((c.fderiv_eq (𝕜 := ℂ)).trans e) v)

theorem jetEquiv_change (v : P.V) :
    k.jetEquiv p v = l.jetEquiv p (k.tangent l (P.atlas.vertex p) v) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [k.jetEquiv_apply,l.jetEquiv_apply,k.tangentEquiv_change l]

theorem jetEquiv_symm_change
    (u : {z : P.U.Pt (DualNumber ℂ) // Affine.push Formal.π z = P.point p}) :
    k.tangent l (P.atlas.vertex p) ((k.jetEquiv p).symm u) = (l.jetEquiv p).symm u := by
  apply (l.jetEquiv p).injective
  rw [← k.jetEquiv_change,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

variable (E : LocalSystem P.atlas.Orb) (ss : E.Semisimple) (a : E.H)

theorem omega_jet_eq
    (u : {z : P.U.Pt (DualNumber ℂ) // Affine.push Formal.π z = P.point p}) :
    k.normal.omega E ss a (P.atlas.vertex p) ((k.jetEquiv p).symm u) =
      l.normal.omega E ss a (P.atlas.vertex p) ((l.jetEquiv p).symm u) := by
  rw [k.omega_change l,k.jetEquiv_symm_change l]

theorem harmonic_jet_eq
    (u : {z : P.U.Pt (DualNumber ℂ) // Affine.push Formal.π z = P.point p}) :
    (k.normal.harmonic E ss a).val (P.atlas.vertex p) ((k.jetEquiv p).symm u) =
      (l.normal.harmonic E ss a).val (P.atlas.vertex p) ((l.jetEquiv p).symm u) :=
  k.omega_jet_eq l p E ss a u

end LeanK6.Divisibility.Algebraic.ClosedHermitianForm
end
