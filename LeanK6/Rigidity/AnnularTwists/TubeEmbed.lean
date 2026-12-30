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

public import LeanK6.Rigidity.AnnularTwists.TubePolar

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

structure ShellEmbedding (f : ℂ → ℂ) : Prop where
  regular : ∀ z ∈ shell, RegularAt f z
  injective : InjOn f shell

theorem Curve.embeddings {γ : ℝ → ℂ} (h : Curve γ) {S : Set ℂ} (hc : IsClosed S)
    (ha : ∀ t, γ t ∉ S) :
    ∃ ε > 0, ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      ShellEmbedding (embed γ δ) ∧ ∀ z ∈ shell, embed γ δ z ∉ S := by
  obtain ⟨r,w⟩ := h.width hc ha
  refine ⟨r/3,by linarith [w.pos],?_⟩
  intro δ hd hδ
  have b : ∀ z ∈ shell, |(coords δ z).2| ≤ r := by
    rintro z ⟨hu,hl⟩
    change |δ * (‖z‖ - 3/2)| ≤ r
    have e : |‖z‖ - 3/2| ≤ 3 := by rw [abs_le]; constructor <;> linarith
    rw [abs_mul,abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left e hd.le).trans (by linarith)
  have d := fun z hz => w.local_data z.arg (angle_mem z) _ (b z hz)
  refine ⟨⟨?_,?_⟩,fun z hz => (d z hz).2⟩
  · intro z hz
    exact h.regular_embed hd.ne' (by linarith [hz.2]) (d z hz).1
  intro z hz y hy e
  obtain ⟨a,c⟩ := w.separate _ (angle_mem z) _ (angle_mem y) _ _ (b z hz) (b y hy) e
  calc
    z = polar δ (coords δ z) := (polar_coords hd.ne' _).symm
    _ = polar δ (coords δ y) := by
      change Circle.exp (coords δ z).1 = Circle.exp (coords δ y).1 at a
      change (coords δ z).2 = (coords δ y).2 at c
      rw [polar,c,a,polar]
    _ = y := polar_coords hd.ne' _

theorem middle_open : IsOpen middle := (isOpen_lt continuous_norm continuous_const).inter
  (isOpen_lt continuous_const continuous_norm)

namespace ShellEmbedding

variable {f : ℂ → ℂ} (h : ShellEmbedding f)
include h

theorem continuous : ContinuousOn f shell :=
  fun z hz => (h.regular z hz).smooth.continuousAt.continuousWithinAt

theorem local_inverse {z : ℂ} (hz : z ∈ middle) :
    ContDiffAt ℝ ∞ (Function.invFunOn f middle) (f z) ∧
      ∀ᶠ w in 𝓝 (f z), w ∈ f '' middle := by
  obtain ⟨g,d,l,r⟩ := (h.regular z (Collar.middle_shell hz)).inverse Complex.finrank_real_complex
  have c : Tendsto g (𝓝 (f z)) (𝓝 z) := by simpa only [l.self_of_nhds] using d.continuousAt.tendsto
  have e := c.eventually (middle_open.mem_nhds hz)
  constructor
  · apply d.congr_of_eventuallyEq
    filter_upwards [e,r] with x hx he
    exact (congrArg (Function.invFunOn f middle) he.symm).trans
      ((h.injective.mono Collar.middle_shell).leftInvOn_invFunOn hx)
  filter_upwards [e,r] with x hx he
  exact ⟨g x,hx,he⟩

theorem opened : IsOpen (f '' middle) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  exact (h.local_inverse hz).2

end ShellEmbedding

end Tube

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
