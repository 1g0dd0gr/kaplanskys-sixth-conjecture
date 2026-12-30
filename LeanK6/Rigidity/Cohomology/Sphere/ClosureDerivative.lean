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

public import LeanK6.Rigidity.Cohomology.Sphere.ClosureIsotopy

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


open Topology Filter

def difference (F : PlaneFamily I) (p : ℂ) (t : I) (d : ℂ) : ℂ :=
  F.move t (p+d) - F.move t p

namespace CompactDiffeo

variable {G : ℂ → ℂ}

theorem shrink_smooth (h : CompactDiffeo G) (t : I) :
    ContDiff ℝ 1 (shrink G t) := by
  by_cases ht : t = 0
  · rw [ht,shrink_start]
    exact contDiff_id
  rw [shrink_scale _ ht]
  exact (h.smooth.comp (contDiff_id.const_smul ((t : ℝ)⁻¹))).const_smul (t : ℝ)

theorem shrink_deriv (h : CompactDiffeo G) {t : I} (ht : t ≠ 0) (z : ℂ) :
    fderiv ℝ (shrink G t) z = fderiv ℝ G ((t : ℝ)⁻¹ • z) := by
  have hi := (hasFDerivAt_id (𝕜 := ℝ) z).const_smul ((t : ℝ)⁻¹)
  have hd := (((h.smooth.differentiable one_ne_zero _).hasFDerivAt.comp z hi).const_smul
    (t : ℝ)).fderiv
  rw [shrink_scale _ ht,hd]
  ext w
  change (t : ℝ) • fderiv ℝ G ((t : ℝ)⁻¹ • z) ((t : ℝ)⁻¹ • w) = _
  rw [map_smul,smul_inv_smul₀ (unitInterval.coe_ne_zero.mpr ht)]

theorem shrink_nonsingular (h : CompactDiffeo G) (t : I) (z : ℂ) :
    Function.Injective (fderiv ℝ (shrink G t) z) := by
  by_cases ht : t = 0
  · rw [ht,shrink_start,fderiv_id]
    exact Function.injective_id
  rw [h.shrink_deriv ht]
  exact h.regular _

theorem shrink_regular (h : CompactDiffeo G) (s : I) {p : ℂ} (hp : p ≠ 0) :
    ContinuousAt (fun q : I × ℂ => fderiv ℝ (shrink G q.1) q.2) (s,p) := by
  let b (q : I × ℂ) := (q.1 : ℝ)
  have hb : Continuous b := continuous_subtypeVal.comp continuous_fst
  by_cases hs : s = 0
  · subst s
    obtain ⟨R,_,hR⟩ := h.support
    have hn : b (0,p) * R < ‖p‖ := by
      simpa [b] using (norm_pos_iff.mpr hp)
    have he : ∀ᶠ q : I × ℂ in 𝓝 (0,p), b q * R < ‖q.2‖ :=
      (hb.mul continuous_const).continuousAt.eventually_lt continuousAt_snd.norm hn
    apply (continuousAt_const (y := ContinuousLinearMap.id ℝ ℂ)).congr_of_eventuallyEq
    filter_upwards [he] with q hq
    have he' : shrink G q.1 =ᶠ[𝓝 q.2] id := by
      filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds hq)] with z hz
      exact shrink_fixed hR _ (le_of_lt hz)
    exact he'.fderiv_eq.trans fderiv_id
  have hn : b (s,p) ≠ 0 := unitInterval.coe_ne_zero.mpr hs
  have hc : ContinuousAt (fun q => (b q)⁻¹ • q.2) (s,p) :=
    (hb.continuousAt.inv₀ hn).smul continuousAt_snd
  apply ((h.smooth.continuous_fderiv one_ne_zero).continuousAt.comp hc).congr_of_eventuallyEq
  filter_upwards [(continuousAt_fst (p := (s,p))).eventually_ne hs] with q hq
  exact h.shrink_deriv hq _

theorem diff_deriv (h : CompactDiffeo G) (p : ℂ) (t : I) (d : ℂ) :
    fderiv ℝ (difference h.alexander p t) d = fderiv ℝ (shrink G t) (p+d) := by
  have hi := (hasFDerivAt_id (𝕜 := ℝ) d).const_add p
  have hd := (((h.shrink_smooth t).differentiable one_ne_zero _).hasFDerivAt.comp d hi).sub_const
    (shrink G t p)
  exact hd.fderiv

theorem centered (h : CompactDiffeo G) {p : ℂ} (hp : p ≠ 0) :
    Centered (difference h.alexander p) where
  continuous :=
    (h.alexander.continuous.comp
      (continuous_fst.prodMk (continuous_const.add continuous_snd))).sub
      (h.alexander.continuous.comp (continuous_fst.prodMk continuous_const))
  smooth t := ((h.shrink_smooth t).comp (contDiff_const.add contDiff_id)).sub contDiff_const
  origin t := by rw [difference,add_zero,sub_self]
  start := by
    funext z
    change shrink G 0 (p+z) - shrink G 0 p = z
    rw [shrink_start,id_eq,id_eq,add_sub_cancel_left]
  regular s := by
    simp only [h.diff_deriv]
    have hh : Continuous (fun q : I × ℂ => (q.1,p+q.2)) :=
      continuous_fst.prodMk (continuous_const.add continuous_snd)
    exact (h.shrink_regular s hp).comp_of_eq hh.continuousAt (by simp)
  nonsingular t := by
    rw [h.diff_deriv]
    exact h.shrink_nonsingular _ _

end CompactDiffeo


end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
