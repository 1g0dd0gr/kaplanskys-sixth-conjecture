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

public import LeanK6.LinkInvariants.Framing.Regular

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function
open scoped RealInnerProductSpace

def Admissible (c : ℝ → ℝ) (d : E3) : Prop :=
  d 1 = 0 → (d 2 = 0 → 0 < c (d 2)) ∧ (d 2 ≠ 0 → c (d 2) = 0)

def cut (c : ℝ → ℝ) (d : E3) : ℂ :=
  ↑(c (d 2) * xySq d - d 0 * d 2) + ↑(-d 1 * ‖d‖) * Complex.I

def gauge (c : ℝ → ℝ) (d w : E3) : ℂ :=
  ↑(-d 2 * w 1 + d 1 * w 2 + c (d 2) * ⟪blackboard d, w⟫) +
    ↑(((d 1 ^ 2 + d 2 ^ 2) * w 0 - d 0 * d 1 * w 1 - d 0 * d 2 * w 2 +
      c (d 2) * ⟪crossBoard d, w⟫) / ‖d‖) * Complex.I

variable {c : ℝ → ℝ} {d w : E3}

@[simp] theorem cut_re (c : ℝ → ℝ) (d : E3) :
    (cut c d).re = c (d 2) * xySq d - d 0 * d 2 := by simp [cut]

@[simp] theorem cut_im (c : ℝ → ℝ) (d : E3) :
    (cut c d).im = -d 1 * ‖d‖ := by simp [cut]

theorem continuous_cut (hc : Continuous c) : Continuous (cut c) := by
  unfold cut xySq
  fun_prop

theorem continuous_gauge {X : Type*} [TopologicalSpace X] {D W : X → E3}
    (hc : Continuous c) (hd : Continuous D) (hw : Continuous W) (hne : ∀ x, D x ≠ 0) :
    Continuous fun x => gauge c (D x) (W x) := by
  have hn : ∀ x, ‖D x‖ ≠ 0 := fun x => norm_ne_zero_iff.mpr (hne x)
  have hb := continuous_blackboard.comp hd
  have hs := continuous_crossBoard.comp hd
  change Continuous (fun x => blackboard (D x)) at hb
  change Continuous (fun x => crossBoard (D x)) at hs
  unfold gauge
  fun_prop (disch := exact hn _)

theorem normalCoord_mul_cut (hd : Nonvertical d) (c : ℝ → ℝ) (w : E3) :
    normalCoord d w * cut c d = gauge c d w := by
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, normalCoord_re, normalCoord_im, cut_re, cut_im,
      quarterTurn, real_inner_smul_left, gauge, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, sub_zero, zero_add, add_zero] <;> field_simp [hd.ne, hd.norm_ne]
  · simp [inner_E3, blackboard, crossBoard, xySq]
    ring
  · rw [norm_sq_E3]
    simp [inner_E3, blackboard, crossBoard, xySq]
    ring

theorem cut_re_sign (hg : Admissible c d) (hy : d 1 = 0) :
    (cut c d).re < 0 ↔ 0 < d 0 * d 2 := by
  rw [cut_re]
  by_cases hz : d 2 = 0
  · have h := (hg hy).1 hz
    have h' : 0 ≤ c (d 2) * xySq d := mul_nonneg h.le (by unfold xySq; positivity)
    rw [show d 0 * d 2 = 0 by rw [hz,mul_zero], sub_zero]
    simp [not_lt.mpr h']
  · simp [(hg hy).2 hz]

theorem cut_ne_zero (hd : Nonvertical d) (hg : Admissible c d) : cut c d ≠ 0 := by
  intro h
  have hy : d 1 = 0 := by
    have hi := congrArg Complex.im h
    simpa [hd.norm_ne] using hi
  have hx := (nonvertical_iff.mp hd).resolve_right (not_ne_iff.mpr hy)
  have hr := congrArg Complex.re h
  simp only [cut_re, Complex.zero_re] at hr
  by_cases hz : d 2 = 0
  · have hp := mul_pos ((hg hy).1 hz) hd
    rw [show d 0 * d 2 = 0 by rw [hz,mul_zero], sub_zero] at hr
    exact hp.ne' hr
  · simp [(hg hy).2 hz, hx, hz] at hr

theorem gauge_ne_zero (h : LinearIndependent ℝ ![d,w]) (hg : Admissible c d) :
    gauge c d w ≠ 0 := by
  by_cases hd : Nonvertical d
  · rw [← normalCoord_mul_cut hd]
    exact mul_ne_zero ((transverse_iff hd).mp h) (cut_ne_zero hd hg)
  rw [nonvertical_iff, not_or, not_ne_iff, not_ne_iff] at hd
  obtain ⟨hx,hy⟩ := hd
  have hd : d ≠ 0 := h.ne_zero 0
  have hz : d 2 ≠ 0 := by
    intro hz
    exact hd (by ext j; fin_cases j <;> simp [hx,hy,hz])
  intro he
  have hw₁ : w 1 = 0 := by
    simpa [gauge,-Complex.ofReal_pow,inner_E3,blackboard,hx,hy,hz] using congrArg Complex.re he
  have hw₀ : w 0 = 0 := by
    simpa [gauge,-Complex.ofReal_pow,inner_E3,crossBoard,xySq,hx,hy,hz,norm_ne_zero_iff.mpr hd] using
      congrArg Complex.im he
  have hw₂ : w 2 ≠ 0 := by
    intro hw₂
    exact (show w ≠ 0 from h.ne_zero 1) (by ext j; fin_cases j <;> simp [hw₀,hw₁,hw₂])
  apply (linearIndependent_fin2.mp h).2 (d 2 / w 2)
  change (d 2 / w 2) • w = d
  ext j
  fin_cases j <;> simp [hx,hy,hw₀,hw₁,hw₂]

end LeanK6.Divisibility.FramingMotion
