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

public import LeanK6.Rigidity.TangentDirections.FlowCutoff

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

def close (F : ℝ → ℂ → ℂ) (a b : ℝ → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  xy (z.re + a z.re * ((F t z).re-z.re)) (z.im + b z.re * ((F t z).im-z.im))

theorem close_id {F : ℝ → ℂ → ℂ} {t : ℝ} {z : ℂ} (a b : ℝ → ℝ) (e : F t z = z) :
    close F a b t z = z := by simp [close,e]

theorem close_eq (F : ℝ → ℂ → ℂ) {t : ℝ} {z : ℂ} {a b : ℝ → ℝ}
    (x : a z.re = 1) (y : b z.re = 1) : close F a b t z = F t z := by simp [close,x,y]

structure Cap (f : ℂ ≃ₜ ℂ) (R B M C D : ℝ) (F : ℝ → ℂ → ℂ) (a b : ℝ → ℝ) : Prop where
  band : Band f R B F
  bound : ∀ t ∈ Icc (0:ℝ) 1, ∀ y, |shiftX F B t y| ≤ M
  x : Fall M (B+1) C a
  y : Fall M (C+1) D b

namespace Cap

variable {f : ℂ ≃ₜ ℂ} {R B M C D : ℝ} {F : ℝ → ℂ → ℂ} {a b : ℝ → ℝ}
  (h : Cap f R B M C D F a b)

include h

theorem smooth : ContDiff ℝ ∞ (fun q : ℝ × ℂ => close F a b q.1 q.2) := by
  have x : ContDiff ℝ ∞ (fun q : ℝ × ℂ => q.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  have y : ContDiff ℝ ∞ (fun q : ℝ × ℂ => q.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  exact xy_smooth (x.add ((h.x.smooth.comp x).mul
    ((Complex.reCLM.contDiff.comp h.band.smooth).sub x))) (y.add ((h.y.smooth.comp x).mul
      ((Complex.imCLM.contDiff.comp h.band.smooth).sub y)))

theorem supp (t : ℝ) (z : ℂ) (hz : D+R < ‖z‖) : close F a b t z = z := by
  have u := h.x.lt
  have v := h.y.lt
  have w := h.band.edge
  rcases lt_or_ge R |z.im| with d|d
  · exact close_id _ _ (h.band.side t z d)
  have x : D < |z.re| := by linarith [Complex.norm_le_abs_re_add_abs_im z]
  rcases lt_abs.mp x with hx|hx
  · simp [close,h.x.right z.re (by linarith),h.y.right z.re hx.le]
  exact close_id _ _ (h.band.left t z (by linarith))

theorem same (t : ℝ) {z : ℂ} (u : z.re ≤ B+1) : close F a b t z = F t z :=
  close_eq _ (h.x.left _ u) (h.y.left _ (by linarith [h.x.lt]))

theorem regular (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : PlaneRegular (close F a b t) := by
  have c : ContDiff ℝ ∞ (close F a b t) := h.smooth.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨c,fun z => ?_⟩
  rcases lt_or_ge z.re (B+1) with l|l
  · have e : close F a b t =ᶠ[𝓝 z] F t := by
      filter_upwards [Complex.continuous_re.continuousAt.eventually (gt_mem_nhds l)] with w hw
      exact h.same t hw.le
    rw [e.fderiv_eq]
    exact (h.band.regular t).nonsingular z
  have u : B < z.re := by linarith
  have d : ∀ᶠ w in 𝓝 z, F t w = xy (w.re + shiftX F B t w.im) (rise F B t w.im) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds u)] with w hw
    exact h.band.tail t ht w hw.le
  refine triangular (c.differentiable (by simp) z)
    (h.x.smooth.differentiable (by simp) _) (h.y.smooth.differentiable (by simp) _)
    (h.band.deriv_x t _) (h.band.deriv_y t _) ?_ ?_
    (h.x.slow _ _ (h.bound t ht _)) ?_ ?_
  · filter_upwards [d] with w hw
    simp [close,hw]
  · filter_upwards [d] with w hw
    simp [close,hw,shiftY]
  · have y := h.y.range z.re
    have m := h.band.positive ht z.im
    rcases y.1.eq_or_lt with e|e
    · rw [←e,zero_mul,add_zero]; exact one_pos
    nlinarith [mul_pos e m, y.2]
  rcases le_or_gt C z.re with w|w
  · exact Or.inl (h.x.right _ w)
  have e : b =ᶠ[𝓝 z.re] fun _ => 1 := by
    filter_upwards [gt_mem_nhds (w.trans (lt_add_one C))] with r hr
    exact h.y.left r hr.le
  exact Or.inr (e.deriv_eq.trans (deriv_const _ _))

theorem first (z : ℂ) : close F a b 0 z = z := close_id _ _ (h.band.first z)

theorem last (z : ℂ) : close F a b 1 z = f z := by
  rcases le_or_gt z.re (B+1) with d|d
  · exact (h.same 1 d).trans (h.band.last z)
  have u : R < ‖z‖ := lt_of_lt_of_le (by linarith [h.band.edge]) (Complex.re_le_norm z)
  have w := h.band.disk.away z u
  exact (close_id _ _ ((h.band.last z).trans w)).trans w.symm

end Cap

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
