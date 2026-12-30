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

public import LeanK6.Rigidity.TangentDirections.FlowBand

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
open Set
open scoped Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

namespace PlaneFlow

theorem component_deriv {f : ℂ → ℂ} {z : ℂ} (L : ℂ →L[ℝ] ℝ)
    {a U : ℝ → ℝ} (hd : DifferentiableAt ℝ f z)
    (ha : DifferentiableAt ℝ a z.re) (hU : DifferentiableAt ℝ U z.im)
    (e : ∀ᶠ w in 𝓝 z, L (f w) = L w + a w.re * U w.im) (v : ℂ) :
    L (fderiv ℝ f z v) = L v + a z.re * (deriv U z.im * v.im)
      + U z.im * (deriv a z.re * v.re) := by
  have h := L.hasFDerivAt.comp z hd.hasFDerivAt
  have d := (L.hasFDerivAt (x := z)).fun_add
    ((ha.hasDerivAt.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt).fun_mul
      (hU.hasDerivAt.comp_hasFDerivAt z Complex.imCLM.hasFDerivAt))
  have u := congrArg (fun A : ℂ →L[ℝ] ℝ => A v) (h.unique (d.congr_of_eventuallyEq e))
  rw [add_assoc]
  exact u

theorem triangular {f : ℂ → ℂ} {z : ℂ} {a b U V : ℝ → ℝ}
    (hd : DifferentiableAt ℝ f z)
    (ha : DifferentiableAt ℝ a z.re) (hb : DifferentiableAt ℝ b z.re)
    (hU : DifferentiableAt ℝ U z.im) (hV : DifferentiableAt ℝ V z.im)
    (e : ∀ᶠ w in 𝓝 z, (f w).re = w.re + a w.re * U w.im)
    (d : ∀ᶠ w in 𝓝 z, (f w).im = w.im + b w.re * V w.im)
    (pos : 0 < 1 + U z.im * deriv a z.re)
    (pos' : 0 < 1 + b z.re * deriv V z.im)
    (zero : a z.re = 0 ∨ deriv b z.re = 0) :
    Function.Injective (fderiv ℝ f z) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have x : (fderiv ℝ f z v).re = v.re + a z.re * (deriv U z.im * v.im)
      + U z.im * (deriv a z.re * v.re) := component_deriv Complex.reCLM hd ha hU e v
  have y : (fderiv ℝ f z v).im = v.im + b z.re * (deriv V z.im * v.im)
      + V z.im * (deriv b z.re * v.re) := component_deriv Complex.imCLM hd hb hV d v
  rw [hv,Complex.zero_re] at x
  rw [hv,Complex.zero_im] at y
  have xx : a z.re = 0 ∨ v.im = 0 → v.re = 0 := by
    intro h
    apply (mul_eq_zero.mp (show (1 + U z.im * deriv a z.re) * v.re = 0 from ?_)).resolve_left pos.ne'
    rcases h with h|h <;> rw [h] at x <;> linarith
  have yy : deriv b z.re = 0 ∨ v.re = 0 → v.im = 0 := by
    intro h
    apply (mul_eq_zero.mp (show (1 + b z.re * deriv V z.im) * v.im = 0 from ?_)).resolve_left pos'.ne'
    rcases h with h|h <;> rw [h] at y <;> linarith
  rcases zero with h|h
  · exact Complex.ext (xx (.inl h)) (yy (.inr (xx (.inl h))))
  exact Complex.ext (xx (.inr (yy (.inl h)))) (yy (.inl h))

theorem vertical {f : ℂ → ℂ} {z : ℂ} {U V : ℝ → ℝ}
    (hd : DifferentiableAt ℝ f z)
    (hinj : Function.Injective (fderiv ℝ f z))
    (hU : DifferentiableAt ℝ U z.im) (hV : DifferentiableAt ℝ V z.im)
    (e : ∀ᶠ w in 𝓝 z, (f w).re = w.re + U w.im)
    (d : ∀ᶠ w in 𝓝 z, (f w).im = w.im + V w.im) :
    1 + deriv V z.im ≠ 0 := by
  intro h
  let v := xy (-(deriv U z.im)) 1
  have m : fderiv ℝ f z v = 0 := by
    apply Complex.ext
    · have k := component_deriv Complex.reCLM hd (differentiableAt_const (c := (1:ℝ))) hU
        (by simpa using e) v
      simpa [v] using k
    have k := component_deriv Complex.imCLM hd (differentiableAt_const (c := (1:ℝ))) hV
      (by simpa using d) v
    simpa [v,h] using k
  have u := congrArg Complex.im (hinj (m.trans (map_zero _).symm))
  simp [v] at u

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
