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

public import LeanK6.Rigidity.Cohomology.Sphere.CenteredMotion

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


open Topology Filter Differential

namespace Centered

def error (U : I → ℂ → ℂ) (β : I → ℂ) (t : I) (d : ℂ) :=
  recover (coeff U t) (β t) (U t d) - d

def denom (U : I → ℂ → ℂ) (β : I → ℂ) (q : I × ℂ) :=
  coeff U q.1 - β q.1 * U q.1 q.2

variable {U : I → ℂ → ℂ} {β : I → ℂ}

theorem denom_cont (h : Centered U) (hc : Continuous β) :
    Continuous (denom U β) :=
  (h.coeff_cont.comp continuous_fst).sub ((hc.comp continuous_fst).mul h.continuous)

theorem denom_near (h : Centered U) (hc : Continuous β) (s : I) :
    ∀ᶠ q : I × ℂ in 𝓝 (s,0), denom U β q ≠ 0 :=
  ((h.denom_cont hc).continuousAt (x := (s,0))).eventually_ne
    (by simpa [denom,h.origin] using h.coeff_ne s)

theorem error_cont (h : Centered U) (hc : Continuous β) (q : I × ℂ)
    (hq : denom U β q ≠ 0) :
    ContinuousAt (Function.uncurry (error U β)) q :=
  (h.continuous.continuousAt.div (h.denom_cont hc).continuousAt hq).sub continuousAt_snd

theorem error_smooth (h : Centered U) (q : I × ℂ)
    (hq : denom U β q ≠ 0) :
    ContDiffAt ℝ 1 (error U β q.1) q.2 := by
  have hf := (h.smooth q.1).contDiffAt (x := q.2)
  have hg : ContDiffAt ℝ 1 (fun z => coeff U q.1 - β q.1 * U q.1 z) q.2 :=
    contDiffAt_const.sub (contDiffAt_const.mul hf)
  unfold error recover
  simp only [div_eq_mul_inv]
  exact (hf.mul (hg.inv hq)).sub contDiffAt_id

theorem error_deriv (h : Centered U) (q : I × ℂ) (hq : denom U β q ≠ 0) :
    fderiv ℝ (error U β q.1) q.2 =
      (coeff U q.1 / (denom U β q)^2) • (fderiv ℝ (U q.1) q.2) -
        ContinuousLinearMap.id ℝ ℂ := by
  have hf := (h.smooth q.1).differentiable one_ne_zero q.2
  have hx := HasDerivAt.comp_hasFDerivAt (h₂ := recover (coeff U q.1) (β q.1))
    q.2 (recover_deriv hq) hf.hasFDerivAt
  exact (hx.sub (hasFDerivAt_id q.2)).fderiv

theorem error_origin (h : Centered U) (β : I → ℂ) (s : I) : error U β s 0 = 0 := by
  rw [error,h.origin,recover,zero_div,sub_zero]

theorem error_zero (h : Centered U) (β : I → ℂ) (s : I) (z : ℂ) :
    fderiv ℝ (error U β s) 0 z = jet U s z / coeff U s - z := by
  have hd : denom U β (s,0) = coeff U s := by simp [denom,h.origin]
  rw [h.error_deriv (s,0) (hd ▸ h.coeff_ne s),hd]
  change (coeff U s / (coeff U s)^2) * (jet U s z) - z = _
  have hs := h.coeff_ne s
  field_simp

theorem error_regular (h : Centered U) (hc : Continuous β) (s : I) :
    ContinuousAt (fun q : I × ℂ => fderiv ℝ (error U β q.1) q.2) (s,0) := by
  have he := h.denom_near hc s
  have hh : ContinuousAt (fun q : I × ℂ => coeff U q.1 / (denom U β q)^2) (s,0) :=
    (h.coeff_cont.comp continuous_fst).continuousAt.div
      ((h.denom_cont hc).continuousAt.pow 2) (pow_ne_zero 2 he.self_of_nhds)
  apply ((hh.smul (h.regular s)).sub
    (continuousAt_const (y := ContinuousLinearMap.id ℝ ℂ))).congr_of_eventuallyEq
  filter_upwards [he] with q hq
  exact h.error_deriv q hq

theorem error_static (h : Centered U) {s : I} {a : ℂ}
    (he : ∀ᶠ d in 𝓝 (0 : ℂ), U s d = fractional a (β s) d) :
    ∀ᶠ d in 𝓝 (0 : ℂ), error U β s d = 0 := by
  have hc := coeff_of_fractional he
  have hn : a ≠ 0 := hc ▸ h.coeff_ne s
  have hg : Continuous (fun d => 1 + β s * d) :=
    continuous_const.add (continuous_const.mul continuous_id)
  filter_upwards [he,(hg.continuousAt (x := 0)).eventually_ne (y := 0) (by simp)]
    with d hd hne
  rw [error,hd,hc,recover_fractional hn hne,sub_self]

theorem error_small (h : Centered U) (hc : Continuous β) (hb : β 0 = 0) {a : ℂ}
    (he : ∀ᶠ d in 𝓝 (0 : ℂ), U 1 d = fractional a (β 1) d) :
    SmallPerturbation (error U β) := by
  refine ⟨h.error_origin _,h.error_static (a := 1) ?_,h.error_static he,?_⟩
  · exact Eventually.of_forall fun d => by simp [h.start,hb,fractional]
  intro s
  have hs : ‖fderiv ℝ (error U β s) 0‖ < 1 :=
    small_norm (h.larger s) (h.error_zero β s)
  filter_upwards [h.denom_near hc s,(h.error_regular hc s).norm.eventually (gt_mem_nhds hs)]
    with q hq hk
  exact ⟨h.error_cont hc _ hq,h.error_smooth _ hq,hk⟩

end Centered


end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
