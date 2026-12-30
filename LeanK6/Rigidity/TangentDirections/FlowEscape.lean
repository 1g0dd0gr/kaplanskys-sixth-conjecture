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

public import LeanK6.Rigidity.TangentDirections.FlowLines
public import LeanK6.Rigidity.TangentDirections.FlowCrossing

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

open Metric

namespace Field

variable {f : ℂ ≃ₜ ℂ} {R : ℝ} {X : ℝ × ℂ → ℂ} (h : Field f R X)

theorem injective (t : ℝ) {z : ℂ} (hz : z.re < -R) :
    Function.Injective (h.uniform.run t z) := by
  have d (a b : ℝ) (hab : a < b) (e : h.uniform.run t z a = h.uniform.run t z b) : False := by
    have u := congrArg (fun w => h.uniform.run t w (-b)) e
    change h.uniform.run t (h.uniform.run t z a) (-b) = h.uniform.run t (h.uniform.run t z b) (-b) at u
    rw [h.uniform.run_add,h.uniform.undo,h.left _ hz (by linarith)] at u
    have k := congrArg Complex.re u
    simp at k
    linarith
  intro a b e
  exact le_antisymm (le_of_not_gt fun l => d b a l e.symm) (le_of_not_gt fun l => d a b l e)

theorem escape (t : ℝ) {z : ℂ} (hz : z.re < -R) :
    ∃ s ≥ 0, R < (h.uniform.run t z s).re := by
  obtain ⟨L,c,l⟩ := h.log t
  have a : Orbit L (h.uniform.run t z) := by
    refine ⟨c,h.injective t hz,fun s => ?_⟩
    rw [l]; exact h.uniform.deriv _ _ _
  have b : Motion L (fun q => h.uniform.run t q.2 q.1) := by
    refine ⟨h.uniform.eval_smooth.continuous.comp
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)),h.uniform.run_zero _,?_⟩
    intro w
    have d := h.uniform.deriv t w 0
    rw [h.uniform.run_zero,←l] at d
    exact d
  obtain ⟨s,hs,m⟩ := a.escape b (h.uniform.run_add t z)
    (isCompact_closedBall (0:ℂ) (2*R + |z.re| + |z.im|))
  refine ⟨s,hs,?_⟩
  by_contra! e
  let w := h.uniform.run t z s
  change w.re ≤ R at e
  have cw : h.uniform.run t w (-s) = z := h.uniform.undo t z s
  have hr := h.disk.positive
  have u : |w.re| ≤ R + |z.re| := by
    rw [abs_le]
    refine ⟨?_,by linarith [abs_nonneg z.re]⟩
    rcases le_or_gt (-R) w.re with d|d
    · linarith [abs_nonneg z.re]
    rw [h.left _ d (by linarith)] at cw
    have k := congrArg Complex.re cw
    rw [Complex.add_re,Complex.ofReal_re] at k
    linarith [neg_le_abs z.re]
  have v : |w.im| ≤ R + |z.im| := by
    rcases le_or_gt |w.im| R with d|d
    · linarith [abs_nonneg z.im]
    rw [h.lateral _ d] at cw
    have k := congrArg Complex.im cw
    rw [Complex.add_im,Complex.ofReal_im,add_zero] at k
    rw [k]
    linarith
  apply m
  rw [mem_closedBall,dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im w).trans (by linarith)

theorem later (t : ℝ) (z : ℂ) {s d : ℝ} (e : R < (h.uniform.run t z s).re)
    (l : s ≤ d) : h.uniform.run t z d = h.uniform.run t z s + (d-s : ℝ) := by
  have a := h.right t e (sub_nonneg.mpr l)
  rwa [h.uniform.run_add,add_sub_cancel] at a

theorem later_bound (t : ℝ) (z : ℂ) {s d : ℝ} (e : R < (h.uniform.run t z s).re)
    (l : s ≤ d) : R < (h.uniform.run t z d).re := by
  rw [h.later t z e l,Complex.add_re,Complex.ofReal_re]
  linarith

end Field

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
