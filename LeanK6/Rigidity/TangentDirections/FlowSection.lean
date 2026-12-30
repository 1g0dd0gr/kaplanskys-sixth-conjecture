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

public import LeanK6.Rigidity.TangentDirections.FlowAngle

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

def normal (b : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (-b)))

theorem normal_pos {b a : ℂ} (h : |a.im-b.im| < Real.pi/2) :
    0 < normal b (Complex.exp a) := by
  change 0 < (Complex.exp (-b) * Complex.exp a).re
  rw [←Complex.exp_add,Complex.exp_re,Complex.add_im,Complex.neg_im,neg_add_eq_sub b.im a.im]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp h))

theorem equal_angles {a b : ℂ} (h : a.im = b.im) :
    Complex.exp b = Real.exp (b.re-a.re) • Complex.exp a := by
  rw [Complex.real_smul,Complex.ofReal_exp,←Complex.exp_add]
  congr 1
  exact Complex.ext (by simp) (by simpa using h.symm)

theorem between {V : Set ℂ} (hV : Convex ℝ V) {x y z a b : ℂ} {r s : ℝ}
    (hx : x ∈ V) (hy : y ∈ V) (hr : 0 < r) (hs : 0 < s)
    (e : r • Complex.exp a = z-x) (f : s • Complex.exp b = y-z)
    (d : a.im = b.im) : z ∈ V := by
  let c := Real.exp (b.re-a.re)
  have hc : 0 < c := Real.exp_pos _
  have h : 0 < s*c+r := by positivity
  have ht : r / (s*c+r) ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos hr h).le,(div_le_one h).mpr (le_add_of_nonneg_left (mul_pos hs hc).le)⟩
  rw [equal_angles d,smul_smul] at f
  have ey : y-x = (s*c+r) • Complex.exp a := by
    rw [add_smul,e,f,sub_add_sub_cancel]
  have k := hV.add_smul_sub_mem hx hy ht
  rwa [ey,smul_smul,div_mul_cancel₀ _ h.ne',e,add_sub_cancel] at k

structure CrossSection (L : ℂ → ℂ) (p : ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  near : ∀ z ∈ closedBall p r, |(L z).im - (L p).im| < Real.pi / 2

theorem local_section {L : ℂ → ℂ} (h : Continuous L) (p : ℂ) :
    ∃ r, CrossSection L p r := by
  have hc : Continuous fun z => |(L z).im - (L p).im| := (h.im.sub continuous_const).abs
  have he : ∀ᶠ z in 𝓝 p, |(L z).im - (L p).im| < Real.pi/2 :=
    (hc.continuousAt (x := p)).eventually (gt_mem_nhds (by simp [Real.pi_pos]))
  obtain ⟨r,hr,e⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  exact ⟨r,hr,fun _ h => e h⟩

def slice (L : ℂ → ℂ) (p : ℂ) (r : ℝ) :=
  closedBall p r ∩ (normal (L p)) ⁻¹' {normal (L p) p}

theorem slice_closed (L : ℂ → ℂ) (p : ℂ) (r : ℝ) : IsClosed (slice L p r) :=
  isClosed_closedBall.inter (isClosed_singleton.preimage (normal _).continuous)

theorem slice_convex (L : ℂ → ℂ) (p : ℂ) (r : ℝ) : Convex ℝ (slice L p r) :=
  (convex_closedBall p r).inter
    ((convex_singleton _).linear_preimage (normal (L p)).toLinearMap)

namespace Orbit

variable {L : ℂ → ℂ} {γ : ℝ → ℂ} {p : ℂ} {r a b : ℝ}

theorem middle (h : Orbit L γ) (k : CrossSection L p r) (hab : a < b)
    (ha : γ a ∈ slice L p r) (hb : γ b ∈ slice L p r) :
    ∃ c ∈ Ioo a b, γ c ∈ slice L p r := by
  obtain ⟨A,hc,diag,sec⟩ := h.angle
  have en : normal (L p) (Complex.exp (A (a,b))) = 0 := by
    have e := congrArg (normal (L p)) (sec a b)
    rw [map_smul,map_sub,show normal (L p) (γ a) = normal (L p) p from ha.2,
      show normal (L p) (γ b) = normal (L p) p from hb.2,sub_self,smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hab.ne')
  have far : Real.pi/2 ≤ |(A (a,b)).im-(L p).im| := by
    by_contra! hh
    exact (normal_pos hh).ne' en
  let f (t : ℝ) := (A (a,t)).im - (A (t,b)).im
  have hf : Continuous f := (hc.im.comp (continuous_const.prodMk continuous_id)).sub
    (hc.im.comp (continuous_id.prodMk continuous_const))
  have hv : (0:ℝ) ∈ f '' Ioo a b := by
    have u := abs_lt.mp (k.near _ ha.1)
    have v := abs_lt.mp (k.near _ hb.1)
    rcases le_abs.mp far with e|e
    · apply intermediate_value_Ioo hab.le hf.continuousOn
      simp only [mem_Ioo,f,diag]
      constructor <;> linarith
    apply intermediate_value_Ioo' hab.le hf.continuousOn
    simp only [mem_Ioo,f,diag]
    constructor <;> linarith
  obtain ⟨c,ht,hf0⟩ := hv
  exact ⟨c,ht,between (slice_convex L p r) ha hb (sub_pos.mpr ht.1)
    (sub_pos.mpr ht.2) (sec a c) (sec c b) (sub_eq_zero.mp hf0)⟩

end Orbit

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
