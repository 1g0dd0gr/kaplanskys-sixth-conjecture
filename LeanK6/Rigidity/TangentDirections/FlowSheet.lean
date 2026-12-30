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

public import LeanK6.Rigidity.TangentDirections.FlowEscape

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

def xy (x y : ℝ) : ℂ := x + y * Complex.I

@[simp] theorem re_xy (x y : ℝ) : (xy x y).re = x := by simp [xy]

@[simp] theorem im_xy (x y : ℝ) : (xy x y).im = y := by simp [xy]

@[simp] theorem xy_re_im (z : ℂ) : xy z.re z.im = z := Complex.re_add_im _

theorem xy_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E → ℝ} (a : ContDiff ℝ ∞ x) (b : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (fun t => xy (x t) (y t)) :=
  (Complex.ofRealCLM.contDiff.comp a).add ((Complex.ofRealCLM.contDiff.comp b).mul contDiff_const)

theorem inj_of_inverse {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g (f z))
    (he : g ∘ f =ᶠ[𝓝 z] id) : Function.Injective (fderiv ℝ f z) := by
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hg hf,fderiv_id] at h
  have u : Function.LeftInverse (fderiv ℝ g (f z)) (fderiv ℝ f z) :=
    fun x => congrArg (fun u : ℂ →L[ℝ] ℂ => u x) h
  exact u.injective

namespace Field

variable {f : ℂ ≃ₜ ℂ} {R : ℝ} {X : ℝ × ℂ → ℂ} (h : Field f R X)

def sheet (t : ℝ) (z : ℂ) :=
  h.uniform.run t (xy (-R-1) z.im) (z.re+(R+1))

theorem sheet_smooth : ContDiff ℝ ∞ (fun q : ℝ × ℂ => h.sheet q.1 q.2) :=
  h.uniform.eval_smooth.comp (contDiff_fst.prodMk
    (((Complex.reCLM.contDiff.comp contDiff_snd).add contDiff_const).prodMk
      (xy_smooth contDiff_const (Complex.imCLM.contDiff.comp contDiff_snd))))

theorem sheet_regular (t : ℝ) : PlaneRegular (h.sheet t) := by
  have c : ContDiff ℝ ∞ (h.sheet t) :=
    h.sheet_smooth.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨c,fun z => ?_⟩
  let a := z.re+(R+1)
  let g (w : ℂ) := h.uniform.run t w (-a) + a
  have d : ContDiff ℝ ∞ g :=
    (h.uniform.eval_smooth.comp (contDiff_const.prodMk
      (contDiff_const.prodMk contDiff_id))).add contDiff_const
  apply inj_of_inverse (c.differentiable (by simp) z) (d.differentiable (by simp) _)
  filter_upwards [(Complex.continuous_re.continuousAt (x := z)).eventually
    (gt_mem_nhds (lt_add_one z.re))] with w hw
  change w.re < z.re + 1 at hw
  change h.uniform.run t (h.sheet t w) (-a) + a = w
  rw [sheet,h.uniform.run_add,h.left _ (by simp) (by rw [re_xy]; unfold a; linarith)]
  apply Complex.ext <;> simp; ring

theorem sheet_first (z : ℂ) : h.sheet 0 z = z := by
  rw [sheet,h.start]
  apply Complex.ext <;> simp; ring

theorem sheet_last (z : ℂ) : h.sheet 1 z = f z := by
  have d : R < ‖xy (-R-1) z.im‖ := by
    apply lt_of_lt_of_le _ (Complex.abs_re_le_norm _)
    rw [re_xy]
    exact lt_abs.mpr (Or.inr (by linarith))
  have e := h.finish (xy (-R-1) z.im) (z.re+(R+1))
  rw [h.disk.away _ d] at e
  refine e.trans (congrArg f ?_)
  apply Complex.ext <;> simp; ring

theorem sheet_left (t : ℝ) {z : ℂ} (hz : z.re < -R) : h.sheet t z = z := by
  rw [sheet,h.left t (by simp) (by rw [re_xy]; linarith)]
  apply Complex.ext <;> simp; ring

theorem sheet_side (t : ℝ) {z : ℂ} (hz : R < |z.im|) : h.sheet t z = z := by
  rw [sheet,h.lateral _ (by rwa [im_xy])]
  apply Complex.ext <;> simp; ring

end Field

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
