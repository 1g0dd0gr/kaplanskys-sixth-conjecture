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

public import LeanK6.Moduli.Stacks.EtaleCharts.DifferentialLocal
public import LeanK6.Moduli.Stacks.Presentations.ClosedHermitianForm

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000

namespace LeanK6.Divisibility.Algebraic
open Filter Topology Metric
open scoped ContDiff

variable {P : Presentation}

namespace Presentation.LinearCharts

variable (L : P.LinearCharts) (x : P.Obj)

def tangentEquiv : P.V ≃ₗ[ℂ] P.U.tangentSpace (P.point x) :=
  (L.c (P.point x)).tangentEquiv (P.objects.tangentDim _)

theorem tangentEquiv_apply (v : P.V) :
    (L.tangentEquiv x v).val = fderiv ℂ (fun z : P.V => (P.point (L.uniformize.c x z)).val) 0 v := by
  have e : (fun z : P.V => ((L.c (P.point x)).e z).val) =ᶠ[𝓝 0]
      (fun z : P.V => (P.point (L.uniformize.c x z)).val) := by
    filter_upwards [isOpen_ball.mem_nhds (L.zero (P.point x))] with z hz
    exact congrArg Subtype.val (L.chart_on hz).symm
  exact DFunLike.congr_fun (e.fderiv_eq (𝕜 := ℂ)) v

theorem tangentEquiv_symm_apply (v : P.U.tangentSpace (P.point x)) :
    (L.tangentEquiv x).symm v =
      fderiv ℂ (L.c (P.point x)).coord (P.point x).val v.val :=
  (L.c (P.point x)).tangentEquiv_symm_apply _ v

def jetEquiv :
    P.V ≃ {p : P.U.Pt (DualNumber ℂ) // Affine.push Formal.π p = P.point x} :=
  (L.c (P.point x)).jetEquiv (P.objects.tangentDim _)

theorem velocity_jetEquiv (v : P.V) :
    Affine.velocity (L.jetEquiv x v).val =
      fderiv ℂ (fun z : P.V => (P.point (L.uniformize.c x z)).val) 0 v :=
  L.tangentEquiv_apply x v

end Presentation.LinearCharts

namespace ClosedHermitianForm

variable (k : ClosedHermitianForm P) (x : P.Obj)

def tangentEquiv : P.V ≃ₗ[ℂ] P.U.tangentSpace (P.point x) :=
  k.charts.tangentEquiv x

theorem tangentEquiv_apply (v : P.V) :
    (k.tangentEquiv x v).val = fderiv ℂ (fun z : P.V => (P.point (k.normal.c x z)).val) 0 v :=
  k.charts.tangentEquiv_apply x v

theorem tangentEquiv_symm_apply (v : P.U.tangentSpace (P.point x)) :
    (k.tangentEquiv x).symm v =
      fderiv ℂ (k.charts.c (P.point x)).coord (P.point x).val v.val :=
  k.charts.tangentEquiv_symm_apply x v

def jetEquiv :
    P.V ≃ {p : P.U.Pt (DualNumber ℂ) // Affine.push Formal.π p = P.point x} :=
  k.charts.jetEquiv x

theorem jetEquiv_apply (v : P.V) :
    (k.jetEquiv x v).val.val = Formal.dual (P.point x).val (k.tangentEquiv x v).val := rfl

theorem velocity_jetEquiv (v : P.V) :
    Affine.velocity (k.jetEquiv x v).val =
      fderiv ℂ (fun z : P.V => (P.point (k.normal.c x z)).val) 0 v :=
  k.tangentEquiv_apply x v

end ClosedHermitianForm

end LeanK6.Divisibility.Algebraic
end
