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

public import LeanK6.Rigidity.Cohomology.Sphere.ComplexPart
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval

namespace FramedMotion


open Topology Filter Differential

structure Centered (U : I → ℂ → ℂ) : Prop where
  continuous : Continuous (Function.uncurry U)
  smooth : ∀ t, ContDiff ℝ 1 (U t)
  origin : ∀ t, U t 0 = 0
  start : U 0 = id
  regular : ∀ s, ContinuousAt (fun q : I × ℂ => fderiv ℝ (U q.1) q.2) (s,0)
  nonsingular : ∀ t, Function.Injective (fderiv ℝ (U t) 0)

namespace Centered

def jet (U : I → ℂ → ℂ) (t : I) := fderiv ℝ (U t) 0

def coeff (U : I → ℂ → ℂ) (t : I) := linear (jet U t)

variable {U : I → ℂ → ℂ}

theorem jet_cont (h : Centered U) : Continuous (jet U) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (h.regular t).comp (f := fun s => (s,(0 : ℂ)))
    (continuousAt_id.prodMk continuousAt_const)

theorem coeff_cont (h : Centered U) : Continuous (coeff U) :=
  linear_cont.comp h.jet_cont

theorem jet_start (h : Centered U) (z : ℂ) : jet U 0 z = z := by
  rw [jet,h.start,fderiv_id]
  rfl

theorem coeff_start (h : Centered U) : coeff U 0 = 1 :=
  (of_multiplier (fun z => (h.jet_start z).trans (one_mul z).symm)).1

theorem larger (h : Centered U) (s : I) : ‖antilinear (jet U s)‖ < ‖coeff U s‖ :=
  Differential.positive h.jet_cont h.jet_start h.nonsingular s

theorem coeff_ne (h : Centered U) (s : I) : coeff U s ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (h.larger s))

def fractional (a b z : ℂ) : ℂ := a * (z / (1 + b * z))

theorem fractional_deriv (a b : ℂ) : HasDerivAt (fractional a b) a 0 := by
  have h := (hasDerivAt_id' (0 : ℂ)).div
    (((hasDerivAt_id' (0 : ℂ)).const_mul b).const_add 1)
    (by change 1 + b * (0 : ℂ) ≠ 0; simp)
  unfold fractional
  simpa [Pi.div_def] using h.const_mul a

theorem coeff_of_fractional {t : I} {a b : ℂ}
    (h : ∀ᶠ d in 𝓝 (0 : ℂ), U t d = fractional a b d) : coeff U t = a := by
  have hd := (HasDerivAt.comp_hasFDerivAt (h₂ := fractional a b) (f := id) (0 : ℂ)
    (fractional_deriv a b) (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ))).congr_of_eventuallyEq (f₁ := U t) h
  apply (of_multiplier (A := jet U t) ?_).1
  intro z
  rw [jet,hd.fderiv]
  rfl

def recover (a b w : ℂ) : ℂ := w / (a - b * w)

theorem recover_deriv {a b w : ℂ} (h : a - b * w ≠ 0) :
    HasDerivAt (recover a b) (a / (a - b*w)^2) w := by
  have hd := (hasDerivAt_id' w).div (((hasDerivAt_id' w).const_mul b).const_sub a) h
  rw [show a / (a - b*w)^2 = (1 * (a - b*w) - w * -(b * 1)) / (a - b*w)^2 by ring]
  exact hd

theorem recover_fractional {a b z : ℂ} (ha : a ≠ 0) (hz : 1 + b*z ≠ 0) :
    recover a b (fractional a b z) = z := by
  have hn : a - b*fractional a b z = a / (1 + b*z) := by
    unfold fractional
    field_simp
    ring
  rw [recover,hn,fractional,div_eq_iff (div_ne_zero ha hz),← mul_div_assoc,← mul_div_assoc,mul_comm]

theorem fractional_recover {a b w : ℂ} (ha : a ≠ 0) (hw : a - b*w ≠ 0) :
    fractional a b (recover a b w) = w := by
  have hn : 1 + b*recover a b w = a / (a - b*w) := by
    unfold recover
    field_simp
    ring
  rw [fractional,hn,recover,div_div_div_cancel_right₀ hw,mul_div_cancel₀ _ ha]

end Centered


end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
