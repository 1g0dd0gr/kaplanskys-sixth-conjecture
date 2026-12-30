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

public import LeanK6.Moduli.MarkedSpheres.TangentEquivalence
public import LeanK6.Rigidity.PeriodForms.Differential

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped ContDiff
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxSize 7000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Patch
open ClosedHermitianForm (coords)
open BoundaryRigidity

variable [NeZero r] {C : Tree m} {p : Labelled m r} (P : Patch C p) (hm : 2 ≤ m)
  {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

def differential (w : Labelled m r → Labelled m r → E) : Tangent.RealMap C.Data E :=
  letI := Module.restrictScalars ℝ ℂ E
  letI := IsScalarTower.restrictScalars ℝ ℂ E
  ((coords E).symm.toLinearMap.restrictScalars ℝ).comp
    (fderiv ℝ (fun d => coords E (w ((P.window hm).symm d) p)) (Chart.origin C)).toLinearMap

theorem in_data (w : Labelled m r → Labelled m r → E) (v : C.Data) :
    coords E (P.differential hm w v) =
      fderiv ℝ (fun d => coords E (w ((P.window hm).symm d) p)) (Chart.origin C) v :=
  LinearEquiv.apply_symm_apply _ _

theorem inverse_zero : (P.transfer hm).symm (Chart.origin C) = 0 :=
  (P.transfer_center hm) ▸ (P.transfer hm).left_inv (P.zero_in hm)

theorem inverse_local :
    ∀ᶠ d in 𝓝 (Chart.origin C), (P.window hm).symm d =
      (stack r hm).K.c p ((P.transfer hm).symm d) := by
  have src := (P.transfer hm).map_source (P.zero_in hm)
  rw [P.transfer_center] at src
  filter_upwards [(P.transfer hm).open_target.mem_nhds src] with d hd
  exact (((immersed hm).normal p).ε.left_inv hd.2).symm

theorem in_patch {w : Labelled m r → Labelled m r → E}
    (h : Tangent.Regular (stack r hm) w) (v : C.Data) :
    P.differential hm w v = Tangent.differential (stack r hm) w p ((P.tangent hm).symm v) := by
  let z := fun t => coords E (w ((stack r hm).K.c p t) p)
  have a : DifferentiableAt ℝ z ((P.transfer hm).symm (Chart.origin C)) := by
    rw [P.inverse_zero]
    exact h.hasDerivative p
  have d := (P.inverse_derivative hm).restrictScalars ℝ
  have e : (fun t => coords E (w ((P.window hm).symm t) p)) =ᶠ[𝓝 (Chart.origin C)]
      z ∘ (P.transfer hm).symm := by
    filter_upwards [P.inverse_local hm] with u hu
    rw [hu]
    rfl
  apply (coords E).injective
  rw [P.in_data, Tangent.in_coordinates, e.fderiv_eq,
    (a.hasFDerivAt.comp _ d).fderiv,P.inverse_zero]
  rfl

theorem in_cover {w : Labelled m r → Labelled m r → E}
    (h : Tangent.Regular (stack r hm) w) (v : (stack r hm).K.E) :
    Tangent.differential (stack r hm) w p v = P.differential hm w (P.tangent hm v) := by
  rw [P.in_patch hm h,ContinuousLinearEquiv.symm_apply_apply]

end Patch

end LeanK6.Divisibility.Moduli
end
