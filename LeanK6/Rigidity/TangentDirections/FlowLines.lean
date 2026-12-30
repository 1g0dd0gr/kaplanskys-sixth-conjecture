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

public import LeanK6.Rigidity.TangentDirections.FlowField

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

def line (z : ℂ) (s : ℝ) : ℂ := z+s

theorem line_deriv (z : ℂ) (s : ℝ) : HasDerivAt (line z) (1:ℂ) s := by
  have e : HasDerivAt (fun r : ℝ => (r:ℂ)) (1:ℂ) s := by
    have d := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id' s)
    simp at d
    exact d
  exact e.const_add z

namespace Field

variable {f : ℂ ≃ₜ ℂ} {R : ℝ} {X : ℝ × ℂ → ℂ} (h : Field f R X)

theorem forward (t : ℝ) (z : ℂ) {s : ℝ} (hs : 0 ≤ s)
    (e : ∀ x ∈ Icc (0:ℝ) s, R < ‖line z x‖) : h.uniform.run t z s = z + s := by
  have d (x : ℝ) (hx : x ∈ Ico (0:ℝ) s) :
      HasDerivAt (line z) (X (t,line z x)) x := by
    rw [h.outside _ _ (e _ ⟨hx.1,hx.2.le⟩)]
    exact line_deriv _ _
  exact ODE_solution_unique_of_mem_Icc_right (a := 0) (b := s) (s := fun _ => univ)
    (v := fun _ w => X (t,w)) (fun _ _ => (h.uniform.lip t).lipschitzOnWith)
    (h.uniform.continuous_run t z).continuousOn
    (fun x _ => (h.uniform.deriv t z x).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (show Continuous (line z) from continuous_const.add Complex.continuous_ofReal).continuousOn
    (fun x hx => (d x hx).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (by simp [line]) (show s ∈ Icc (0:ℝ) s from ⟨hs,le_rfl⟩)

theorem left (t : ℝ) {z : ℂ} {s : ℝ} (hz : z.re < -R) (hs : z.re+s < -R) :
    h.uniform.run t z s = z + s := by
  rcases le_total 0 s with a|a
  · apply h.forward t z a
    intro x hx
    apply lt_of_lt_of_le _ (Complex.abs_re_le_norm _)
    rw [line,Complex.add_re,Complex.ofReal_re]
    exact lt_abs.mpr (Or.inr (by linarith [hx.2]))
  have u := h.forward t (z+s) (neg_nonneg.mpr a) (by
    intro x hx
    apply lt_of_lt_of_le _ (Complex.abs_re_le_norm _)
    simp only [line,Complex.add_re,Complex.ofReal_re]
    exact lt_abs.mpr (Or.inr (by linarith [hx.2])))
  rw [Complex.ofReal_neg,add_neg_cancel_right] at u
  have v := h.uniform.undo t (z+s) (-s)
  rwa [u,neg_neg] at v

theorem right (t : ℝ) {z : ℂ} {s : ℝ} (hz : R < z.re) (hs : 0 ≤ s) :
    h.uniform.run t z s = z + s := by
  apply h.forward t z hs
  intro x hx
  apply lt_of_lt_of_le _ (Complex.re_le_norm _)
  rw [line,Complex.add_re,Complex.ofReal_re]
  exact hz.trans_le (le_add_of_nonneg_right hx.1)

theorem lateral (t : ℝ) {z : ℂ} (hz : R < |z.im|) (s : ℝ) :
    h.uniform.run t z s = z + s := by
  apply congrFun (h.uniform.unique (f := line z) (by simp [line]) ?_)
  intro x
  have hx : R < ‖line z x‖ := by
    apply lt_of_lt_of_le _ (Complex.abs_im_le_norm _)
    simpa [line] using hz
  rw [h.outside _ _ hx]
  exact line_deriv _ _

theorem start (z : ℂ) (s : ℝ) : h.uniform.run 0 z s = z + s := by
  apply congrFun (h.uniform.unique (f := line z) (by simp [line]) ?_)
  intro x; rw [h.first]; exact line_deriv _ _

theorem finish (z : ℂ) (s : ℝ) : h.uniform.run 1 (f z) s = f (z + s) := by
  apply congrFun (h.uniform.unique (f := f ∘ line z) (by simp [line]) ?_)
  intro x
  rw [Function.comp_apply,h.last]
  exact (h.disk.smooth.differentiable _).hasFDerivAt.comp_hasDerivAt x (line_deriv _ _)

end Field

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
