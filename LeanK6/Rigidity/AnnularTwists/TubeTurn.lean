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

public import LeanK6.Rigidity.AnnularTwists.TubeEmbed

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval ContDiff

namespace Tube

def extend (f : ℂ → ℂ) (s : ℝ) (w : ℂ) : ℂ :=
  if w ∈ f '' middle then f (Spin.atTime s (Function.invFunOn f middle w)) else w

theorem stays (s : ℝ) {z : ℂ} (h : z ∈ middle) : Spin.atTime s z ∈ middle := by
  simpa only [middle,mem_ofPred,Spin.length] using h

theorem reverse {z : ℂ} (h : z ∉ band) : Spin.atTime (-1) z = z := by
  have e := Spin.cancel 1 z
  rw [Spin.finish h] at e
  exact e

namespace ShellEmbedding

variable {f : ℂ → ℂ} (h : ShellEmbedding f)
include h

theorem on_image (s : ℝ) {z : ℂ} (hz : z ∈ middle) :
    extend f s (f z) = f (Spin.atTime s z) := by
  rw [extend,ite_eq_left (mem_image_of_mem _ hz),
    (h.injective.mono Collar.middle_shell).leftInvOn_invFunOn hz]

theorem outside (s : ℝ) (hs : ∀ z : ℂ, z ∉ band → Spin.atTime s z = z)
    {w : ℂ} (hw : w ∉ f '' band) : extend f s w = w := by
  by_cases c : w ∈ f '' middle
  · obtain ⟨z,hz,rfl⟩ := c
    rw [h.on_image s hz,hs z (fun b => hw (mem_image_of_mem _ b))]
  exact ite_eq_right c

theorem smooth_extend (s : ℝ) (hs : ∀ z : ℂ, z ∉ band → Spin.atTime s z = z) :
    ContDiff ℝ ∞ (extend f s) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases c : w ∈ f '' middle
  · obtain ⟨z,hz,rfl⟩ := c
    obtain ⟨d,u⟩ := h.local_inverse hz
    have r : Function.invFunOn f middle (f z) = z :=
      (h.injective.mono Collar.middle_shell).leftInvOn_invFunOn hz
    have a : ContDiffAt ℝ ∞ f (Spin.atTime s (Function.invFunOn f middle (f z))) := by
      rw [r]
      exact (h.regular _ (Collar.middle_shell (stays s hz))).smooth
    have b' := (Spin.smooth s).contDiffAt.comp (f z) d
    have b := a.comp (f z) b'
    apply b.congr_of_eventuallyEq
    filter_upwards [u] with x hx
    exact ite_eq_left hx
  have cl := (Collar.band_compact.image_of_continuousOn
    (h.continuous.mono Collar.band_shell)).isClosed
  have a : w ∈ (f '' band)ᶜ := fun e => c (image_mono Collar.band_middle e)
  apply contDiffAt_id.congr_of_eventuallyEq
  filter_upwards [cl.isOpen_compl.mem_nhds a] with z hz
  exact h.outside s hs hz

theorem cancel (s : ℝ) (w : ℂ) : extend f (-s) (extend f s w) = w := by
  by_cases c : w ∈ f '' middle
  · obtain ⟨z,hz,rfl⟩ := c
    rw [h.on_image s hz,h.on_image (-s) (stays s hz),Spin.cancel]
  simp only [extend,ite_eq_right c]

def turn : ℂ ≃ₜ ℂ where
  toFun := extend f 1
  invFun := extend f (-1)
  left_inv := h.cancel 1
  right_inv w := by simpa only [neg_neg] using h.cancel (-1) w
  continuous_toFun := (h.smooth_extend 1 (fun _ a => Spin.finish a)).continuous
  continuous_invFun := (h.smooth_extend (-1) (fun _ a => reverse a)).continuous

end ShellEmbedding

end Tube

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
