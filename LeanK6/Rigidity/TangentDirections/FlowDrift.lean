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

public import LeanK6.Rigidity.TangentDirections.FlowPartial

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

def shiftY (F : ℝ → ℂ → ℂ) (B t y : ℝ) : ℝ := rise F B t y - y

theorem time_partial {g : ℝ → ℝ → ℝ} (h : ContDiff ℝ ∞ (fun q : ℝ × ℝ => g q.1 q.2))
    (y : ℝ) : Continuous (fun t => deriv (g t) y) := by
  let G := fun q : ℝ × ℝ => g q.1 q.2
  have d : Continuous (fun t : ℝ => fderiv ℝ G (t,y) (0,1)) :=
    ((h.continuous_fderiv (by simp)).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  apply d.congr
  intro t
  exact (((h.differentiable (by simp) (t,y)).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_right t y)).hasDerivAt).deriv.symm

namespace Band

variable {f : ℂ ≃ₜ ℂ} {R B : ℝ} {F : ℝ → ℂ → ℂ} (h : Band f R B F)
include h

theorem smooth_x : ContDiff ℝ ∞ (fun q : ℝ × ℝ => shiftX F B q.1 q.2) :=
  (Complex.reCLM.contDiff.comp (h.smooth.comp (contDiff_fst.prodMk
    (xy_smooth contDiff_const contDiff_snd)))).sub contDiff_const

theorem smooth_y : ContDiff ℝ ∞ (fun q : ℝ × ℝ => shiftY F B q.1 q.2) :=
  (Complex.imCLM.contDiff.comp (h.smooth.comp (contDiff_fst.prodMk
    (xy_smooth contDiff_const contDiff_snd)))).sub contDiff_snd

theorem deriv_x (t : ℝ) : Differentiable ℝ (shiftX F B t) :=
  (h.smooth_x.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

theorem deriv_y (t : ℝ) : Differentiable ℝ (shiftY F B t) :=
  (h.smooth_y.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

theorem nonzero {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (y : ℝ) :
    1 + deriv (shiftY F B t) y ≠ 0 := by
  let z := xy (B+1) y
  have e : ∀ᶠ w in 𝓝 z, B < w.re := Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (by simp [z]))
  have d := vertical ((h.regular t).differentiable z) ((h.regular t).nonsingular z)
    (h.deriv_x t _) (h.deriv_y t _) (by
      filter_upwards [e] with w hw
      rw [h.tail t ht w hw.le,re_xy]) (by
      filter_upwards [e] with w hw
      rw [h.tail t ht w hw.le,im_xy,shiftY,add_sub_cancel])
  simpa [z] using d

theorem positive {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (y : ℝ) :
    0 < 1 + deriv (shiftY F B t) y := by
  let g (s : ℝ) := 1 + deriv (shiftY F B s) y
  have d : Continuous g := continuous_const.add (time_partial h.smooth_y y)
  have e : shiftY F B 0 = fun _ => 0 := funext fun w => by simp [shiftY,rise,h.first]
  have g₀ : g 0 = 1 := by simp [g,e]
  by_contra! u
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht.1 d.continuousOn
    (show (0:ℝ) ∈ Icc (g t) (g 0) from ⟨u,by rw [g₀]; exact zero_le_one⟩)
  exact h.nonzero ⟨hs.1,hs.2.trans ht.2⟩ y he

theorem bounded :
    ∃ M > 0, ∀ t ∈ Icc (0:ℝ) 1, ∀ y, |shiftX F B t y| ≤ M := by
  obtain ⟨N,hN⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1 ×ˢ Icc (-R) R) h.smooth_x.continuous.continuousOn
  refine ⟨max N 1,lt_of_lt_of_le one_pos (le_max_right _ _),fun t ht y => ?_⟩
  rcases le_or_gt |y| R with hy|hy
  · have d := hN (t,y) ⟨ht,abs_le.mp hy⟩
    rw [Real.norm_eq_abs] at d
    exact d.trans (le_max_left _ _)
  rw [shiftX,h.side t _ (by rwa [im_xy]),re_xy,sub_self,abs_zero]
  exact le_trans zero_le_one (le_max_right _ _)

end Band

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
