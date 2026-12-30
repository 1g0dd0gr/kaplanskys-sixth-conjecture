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

public import LeanK6.Moduli.MarkedSpheres.Form
public import LeanK6.Rigidity.PeriodForms.Maps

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
open LeanK6.Divisibility.BoundaryRigidity

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Patch

variable {n : ℕ} [NeZero r] {C : Tree m} {D : Tree n}
    {p : Labelled m r} {f : Labelled m r → Labelled n r}
    {hm : 2 ≤ m} {hn : 2 ≤ n} (hf : (stack r hm).K.Hol (stack r hn).K f)
    (P : Patch C p) (Q : Patch D (f p))

def express (hm : 2 ≤ m) (hn : 2 ≤ n) (f : Labelled m r → Labelled n r)
    (P : Patch C p) (Q : Patch D (f p)) (z : C.Data) : D.Data :=
  Q.window hn (f ((P.window hm).symm z))

theorem map_origin : express hm hn f P Q (Chart.origin C) = Chart.origin D := by
  rw [express,P.at_inverse,Q.at_center]

include hf
theorem local_map :
    express hm hn f P Q =ᶠ[𝓝 (Chart.origin C)]
      (Q.transfer hn) ∘ (hf p).choose ∘ (P.transfer hm).symm := by
  obtain ⟨_,_,h⟩ := (hf p).choose_spec
  have a : Tendsto (P.transfer hm).symm (𝓝 (Chart.origin C)) (𝓝 0) :=
    (P.inverse_zero hm) ▸ (show Tendsto _ _ _ from (P.backward hm).continuousAt)
  filter_upwards [P.inverse_local hm,a.eventually h] with z hz ez
  rw [express,hz,ez]
  rfl

theorem smooth_map : ContDiffAt ℂ ∞ (express hm hn f P Q) (Chart.origin C) := by
  obtain ⟨h,h0,_⟩ := (hf p).choose_spec
  refine ContDiffAt.congr_of_eventuallyEq ?_ (local_map hf P Q)
  have k : ContDiffAt ℂ ∞ (hf p).choose ((P.transfer hm).symm (Chart.origin C)) := by
    rw [P.inverse_zero]
    exact h
  have l : ContDiffAt ℂ ∞ (Q.transfer hn)
      (((hf p).choose ∘ (P.transfer hm).symm) (Chart.origin C)) := by
    rw [Function.comp_apply,P.inverse_zero,h0]
    exact (Q.forward hn).of_le (by simp)
  exact l.comp _ (k.comp _ ((P.backward hm).of_le (by simp)))

theorem derivative_map (v : C.Data) :
    fderiv ℝ (express hm hn f P Q) (Chart.origin C) v =
      Q.tangent hn (Tangent.direction (s:=stack r hm) (t:=stack r hn) (f:=f) hf p
        ((P.tangent hm).symm v)) := by
  obtain ⟨h,h0,_⟩ := (hf p).choose_spec
  have k : DifferentiableAt ℝ (hf p).choose ((P.transfer hm).symm (Chart.origin C)) := by
    rw [P.inverse_zero]
    exact (h.differentiableAt (by simp)).restrictScalars ℝ
  have l : HasFDerivAt (Q.transfer hn) ((Q.tangent hn).toContinuousLinearMap.restrictScalars ℝ)
      (((hf p).choose ∘ (P.transfer hm).symm) (Chart.origin C)) := by
    rw [Function.comp_apply,P.inverse_zero,h0]
    exact (((Q.forward hn).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ)
  rw [(local_map hf P Q).fderiv_eq,
    (l.comp _ (k.hasFDerivAt.comp _ ((P.inverse_derivative hm).restrictScalars ℝ))).fderiv,
    P.inverse_zero]
  rfl

end Patch

end LeanK6.Divisibility.Moduli
end
