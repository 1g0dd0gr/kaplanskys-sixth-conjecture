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

public import LeanK6.Rigidity.Cohomology.Sphere.RadialContraction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue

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


open Topology Filter Local

structure SmallPerturbation (W : I → ℂ → ℂ) : Prop where
  origin : ∀ t, W t 0 = 0
  start : ∀ᶠ d in 𝓝 (0 : ℂ), W 0 d = 0
  finish : ∀ᶠ d in 𝓝 (0 : ℂ), W 1 d = 0
  small : ∀ t, ∀ᶠ q : I × ℂ in 𝓝 (t,0),
    ContinuousAt (Function.uncurry W) q ∧ ContDiffAt ℝ 1 (W q.1) q.2 ∧
      ‖fderiv ℝ (W q.1) q.2‖ < 1

namespace SmallPerturbation

variable {W : I → ℂ → ℂ}

theorem choose_radius (h : SmallPerturbation W) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ 2*r ≤ ρ ∧ ∀ t d, ‖d‖ ≤ r →
      (t = 0 ∨ t = 1 → W t d = 0) ∧ ContinuousAt (Function.uncurry W) (t,d) ∧
      ContDiffAt ℝ 1 (W t) d ∧ ‖fderiv ℝ (W t) d‖ < 1 := by
  have hh (t : I) : ∀ᶠ q : I × ℂ in 𝓝 (t,0),
      (q.1 = 0 ∨ q.1 = 1 → W q.1 q.2 = 0) ∧ ContinuousAt (Function.uncurry W) q ∧
        ContDiffAt ℝ 1 (W q.1) q.2 ∧ ‖fderiv ℝ (W q.1) q.2‖ < 1 := by
    filter_upwards [h.small t,continuousAt_snd.tendsto.eventually h.start,
      continuousAt_snd.tendsto.eventually h.finish] with q hq ha hb
    refine ⟨?_,hq⟩
    rintro (e|e)
    · rwa [e]
    · rwa [e]
  obtain ⟨r,hr,k⟩ := uniform_germ (P := fun t d =>
    (t = 0 ∨ t = 1 → W t d = 0) ∧ ContinuousAt (Function.uncurry W) (t,d) ∧
      ContDiffAt ℝ 1 (W t) d ∧ ‖fderiv ℝ (W t) d‖ < 1) hh
  refine ⟨min r (ρ/2),lt_min hr (half_pos hρ),by linarith [min_le_right r (ρ/2)],
    fun t d hd => k t d ?_⟩
  rw [sub_zero]
  exact hd.trans (min_le_left _ _)

theorem strict_lipschitz {r : ℝ} (hr : 0 < r) {u : ℂ → ℂ}
    (h : ∀ d, ‖d‖ ≤ r → ContDiffAt ℝ 1 u d ∧ ‖fderiv ℝ u d‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ C < 1 ∧ ∀ z w, ‖z‖ ≤ r → ‖w‖ ≤ r →
      ‖u z - u w‖ ≤ C * ‖z-w‖ := by
  let B := Metric.closedBall (0 : ℂ) r
  have hb {z : ℂ} : z ∈ B ↔ ‖z‖ ≤ r := by rw [Metric.mem_closedBall,dist_zero_right]
  have hc : ContinuousOn (fun d => ‖fderiv ℝ u d‖) B :=
    fun d hd => ((h d (hb.mp hd)).1.continuousAt_fderiv one_ne_zero).norm.continuousWithinAt
  obtain ⟨d,hd,k⟩ := (isCompact_closedBall _ _).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hr.le⟩ hc
  exact ⟨_,norm_nonneg _,(h d (hb.mp hd)).2,fun z w hz hw =>
    (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
      (fun i hi => (h i (hb.mp hi)).1.differentiableAt one_ne_zero)
      (fun i hi => k hi) (hb.mpr hw) (hb.mpr hz)⟩

theorem extend (h : SmallPerturbation W) (p : ℂ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ F : PlaneFamily I, (∀ t z, ρ ≤ ‖z-p‖ → F.move t z = z) ∧
      (∀ t, t = 0 ∨ t = 1 → ∀ z, F.move t z = z) ∧
      ∀ s, ∀ᶠ q : I × ℂ in 𝓝 (s,0),
        F.move q.1 (p + q.2) = p + q.2 + W q.1 q.2 := by
  obtain ⟨r,hr,hr',k⟩ := h.choose_radius ρ hρ
  let g (t : I) (z : ℂ) := z + W t (retract r (z-p))
  have far (t : I) (z : ℂ) (hz : ρ ≤ ‖z-p‖) : g t z = z := by
    simp only [g,retract_outer r (hr'.trans hz),h.origin,add_zero]
  have hc : Continuous (fun q : I × ℂ => g q.1 q.2) := by
    rw [continuous_iff_continuousAt]
    intro q
    apply continuousAt_snd.add
    let b (u : I × ℂ) := (u.1,retract r (u.2-p))
    have hb : Continuous b := continuous_fst.prodMk
      ((retract_continuous r).comp (continuous_snd.sub continuous_const))
    exact (k q.1 _ (retract_bound hr.le (q.2-p))).2.1.comp (f := b) (hb.continuousAt (x := q))
  have hb (t : I) : Function.Bijective (g t) := by
    obtain ⟨C,hC,hC',hu⟩ := strict_lipschitz hr (u := W t) (fun d hd => (k t d hd).2.2)
    apply perturb_bijective (f := fun z => W t (retract r (z-p))) hC hC'
    intro z w
    refine (hu _ _ (retract_bound hr.le _) (retract_bound hr.le _)).trans
      (mul_le_mul_of_nonneg_left ?_ hC)
    simpa only [sub_sub_sub_cancel_right] using retract_sub r (z-p) (w-p)
  have hs : ∃ R : ℝ, 0 < R ∧ ∀ t z, R ≤ ‖z‖ → g t z = z := by
    refine ⟨ρ+‖p‖,by positivity,fun t z hz => far _ _ ?_⟩
    exact (le_sub_iff_add_le.mpr hz).trans (norm_sub_norm_le z p)
  refine ⟨⟨g,hc,hb,hs⟩,far,fun t ht z => ?_,fun s => ?_⟩
  · change g t z = z
    simp only [g,(k t _ (retract_bound hr.le _)).1 ht,add_zero]
  filter_upwards [continuousAt_snd.tendsto (Metric.closedBall_mem_nhds _ hr)] with q hq
  change q.2 ∈ Metric.closedBall (0 : ℂ) r at hq
  rw [Metric.mem_closedBall,dist_zero_right] at hq
  simp only [g,add_sub_cancel_left,retract_inner r hq]

end SmallPerturbation


end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
