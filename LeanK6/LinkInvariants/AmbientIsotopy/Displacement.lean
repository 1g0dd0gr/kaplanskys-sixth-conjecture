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

public import LeanK6.LinkInvariants.AmbientIsotopy.Relative

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.LinkApprox.Ambient
open Set Function Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def drift (f g p q : ℝ → E) (s a : ℝ) : E :=
  ribbon p q s a - ribbon f g s a

def longitudinal (f g : ℝ → E) (d e : E) (s t b : ℝ) : E :=
  secantSlope f d s t + b • secantSlope g e s t

theorem ribbon_difference (f g : ℝ → E) (d e : E) (s t a b : ℝ) :
    ribbon f g t b - ribbon f g s a =
      pairSum (t - s, b - a) (longitudinal f g d e s t b) (g s) := by
  simp only [pairSum, longitudinal, ribbon, smul_add, smul_comm (t - s) b, smul_secantSlope]
  module

theorem drift_difference (f g p q : ℝ → E) (d e : E) (s t a b : ℝ) :
    drift f g p q t b - drift f g p q s a =
      pairSum (t - s, b - a)
        (longitudinal p q d e s t b - longitudinal f g d e s t b) (q s - g s) := by
  rw [drift, drift, sub_sub_sub_comm, ribbon_difference p q d e, ribbon_difference f g d e]
  unfold pairSum
  module

variable {f g : ℝ → E} {n : ℕ → ℕ} {s t a b : ℕ → ℝ}
  {v w : ℕ → ℤ → E} {x κ : ℝ}

theorem tendsto_drift (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hn : Tendsto n atTop atTop) (hv : ∀ᶠ i in atTop, Nearby f (n i) (v i))
    (hw : ∀ᶠ i in atTop, Nearby g (n i) (w i))
    (hs : Tendsto s atTop (𝓝 x)) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun i => drift f g (polygon (v i) (n i)) (polygon (w i) (n i)) (s i) (a i))
      atTop (𝓝 0) := by
  have h₁ := (tendsto_polygon hf hn hv hs).add (ha.smul (tendsto_polygon hg hn hw hs))
  have h₂ := (hf.tendsto.comp hs).add (ha.smul (hg.tendsto.comp hs))
  simpa only [drift, ribbon, comp_apply, sub_self] using h₁.sub h₂

theorem near_drift_bound (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hi : LinearIndependent ℝ ![deriv f x, g x]) (hk : 0 < κ)
    (hn : Tendsto n atTop atTop) (hv : ∀ᶠ i in atTop, Nearby f (n i) (v i))
    (hw : ∀ᶠ i in atTop, Nearby g (n i) (w i))
    (hs : Tendsto s atTop (𝓝 x)) (ht : Tendsto t atTop (𝓝 x))
    (hb : Tendsto b atTop (𝓝 0)) (a : ℕ → ℝ) :
    ∀ᶠ i in atTop, dist
        (drift f g (polygon (v i) (n i)) (polygon (w i) (n i)) (s i) (a i))
        (drift f g (polygon (v i) (n i)) (polygon (w i) (n i)) (t i) (b i)) ≤
      κ * dist (ribbon f g (s i) (a i)) (ribbon f g (t i) (b i)) := by
  have h₁ := (tendsto_secantSlope_source hf hs ht).add
    (hb.smul (tendsto_secantSlope_source hg hs ht))
  have h₂ := (tendsto_secantSlope_polygon hf hn hv hs ht).add
    (hb.smul (tendsto_secantSlope_polygon hg hn hw hs ht))
  rw [zero_smul, add_zero] at h₁ h₂
  have h₃ := h₂.sub h₁
  have h₄ := hg.continuous.continuousAt.tendsto.comp hs
  have h₅ := (tendsto_polygon hg.continuous.continuousAt hn hw hs).sub h₄
  rw [sub_self] at h₃ h₅
  filter_upwards [eventually_pairSum_bound hi hk h₃ h₅ h₁ h₄] with i h
  rw [dist_comm, dist_comm (ribbon f g (s i) _), dist_eq_norm, dist_eq_norm,
    drift_difference f g _ _ (deriv f x) (deriv g x),
    ribbon_difference f g (deriv f x) (deriv g x)]
  exact h (t i - s i, b i - a i)

theorem periodic_drift {p q : ℝ → E} (hf : Periodic f 1) (hg : Periodic g 1)
    (hp : Periodic p 1) (hq : Periodic q 1) (r : ℝ) :
    Periodic (fun s => drift f g p q s r) 1 := by
  intro s
  simp only [drift, ribbon, hf s, hg s, hp s, hq s]

end LeanK6.Divisibility.LinkApprox.Ambient
