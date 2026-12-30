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

public import LeanK6.Moduli.MarkedSpheres.Window

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Harmonic.Line
open scoped ContDiff

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {x : E} {y : F}

theorem inverse_tangent {e : OpenPartialHomeomorph E F} (hx : x ∈ e.source) (he : e x = y)
    (f : DifferentiableAt ℂ e x) (g : DifferentiableAt ℂ e.symm y) :
    Function.LeftInverse (fderiv ℂ e.symm y) (fderiv ℂ e x) := by
  subst y
  have h : HasFDerivAt (e.symm ∘ e) (ContinuousLinearMap.id ℂ E) x := by
    apply (hasFDerivAt_id (𝕜:=ℂ) x).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hx] with a ha
    exact e.left_inv ha
  have v := (g.hasFDerivAt.comp x f.hasFDerivAt).unique h
  exact fun b => DFunLike.congr_fun v b

def tangentOf {e : OpenPartialHomeomorph E F} (hx : x ∈ e.source) (he : e x = y)
    (f : DifferentiableAt ℂ e x) (g : DifferentiableAt ℂ e.symm y) :
    E ≃L[ℂ] F :=
  ContinuousLinearEquiv.ofContinuousLinearMap (fderiv ℂ e x) (fderiv ℂ e.symm y)
    (ContinuousLinearMap.ext
      (inverse_tangent (e:=e.symm) (he ▸ e.map_source hx) (he ▸ e.left_inv hx) g f))
    (ContinuousLinearMap.ext (inverse_tangent hx he f g))

namespace Patch

variable [NeZero r] {C : Tree m} {p : Labelled m r} (P : Patch C p) (hm : 2 ≤ m)

def transfer : OpenPartialHomeomorph (stack r hm).K.E C.Data :=
  ((immersed hm).normal p).ε.symm.trans (P.window hm)

theorem zero_in : (0 : (stack r hm).K.E) ∈ (P.transfer hm).source := by
  refine ⟨((immersed hm).normal p).sub (Metric.mem_ball_self ((immersed hm).normal p).pos),?_⟩
  change (kahler hm).c p 0 ∈ (P.window hm).source
  rw [Elliptic.ClosedHermitianForm.centre]
  exact P.at_source hm

theorem transfer_center : P.transfer hm 0 = Chart.origin C := by
  change P.window hm ((kahler hm).c p 0) = _
  rw [Elliptic.ClosedHermitianForm.centre,P.at_center]

theorem forward : ContDiffAt ℂ ω (P.transfer hm) 0 := by
  have v := kahler_coordinates hm (P.window_vicinity hm (P.at_source hm))
  exact v.congr_of_eventuallyEq (.of_forall (fun z => P.window_coord hm _))

theorem backward : ContDiffAt ℂ ω (P.transfer hm).symm (Chart.origin C) := by
  have v := P.regular hm (P.at_target hm)
  have a := (stack_criterion hm (p:=(P.window hm).symm)
    ((P.window hm).continuousAt_symm (P.at_target hm)) v.vicinity).mpr v.coordinates
  rw [P.at_inverse hm] at a
  exact a

def tangent : (stack r hm).K.E ≃L[ℂ] C.Data :=
  tangentOf (P.zero_in hm) (P.transfer_center hm)
    ((P.forward hm).differentiableAt (by simp)) ((P.backward hm).differentiableAt (by simp))

theorem inverse_derivative :
    HasFDerivAt (P.transfer hm).symm (P.tangent hm).symm.toContinuousLinearMap (Chart.origin C) :=
  ((P.backward hm).differentiableAt (by simp)).hasFDerivAt

end Patch

end LeanK6.Divisibility.Moduli
end
