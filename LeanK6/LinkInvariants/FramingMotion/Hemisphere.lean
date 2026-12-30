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

public import LeanK6.LinkInvariants.FramingMotion.Change

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function
open scoped RealInnerProductSpace

def pair (x y : ℝ) : ℂ := ↑x + ↑y * Complex.I

@[simp] theorem pair_re (x y : ℝ) : (pair x y).re = x := by simp [pair]

@[simp] theorem pair_im (x y : ℝ) : (pair x y).im = y := by simp [pair]

def hemiCut (s : ℝ) (d : E3) : ℂ :=
  pair (xySq d + s * d 1 * ‖d‖) (-s * d 0 * d 2)

def hemiGauge (s : ℝ) (d w : E3) : ℂ :=
  pair (((‖d‖ + s * d 1) * ⟪blackboard d, w⟫ - s * d 2 * (d 2 * w 0 - d 0 * w 2)) / ‖d‖)
    (((‖d‖ + s * d 1) * ⟪crossBoard d, w⟫ -
      s * d 2 * (-d 0 * d 1 * w 0 + (d 0 ^ 2 + d 2 ^ 2) * w 1 - d 1 * d 2 * w 2)) / ‖d‖ ^ 2)

def horizontalRatio (d : E3) : ℂ := pair (d 0) (d 2) / pair (d 0) (-d 2)

def principalRatio (d : E3) : ℂ := Complex.log (hemiCut (-1) d) - Complex.log (hemiCut 1 d)

variable {s : ℝ} {d w : E3} {X : Type*} [TopologicalSpace X] {D W : X → E3}

theorem continuous_hemiCut (s : ℝ) : Continuous (hemiCut s) := by
  unfold hemiCut pair xySq
  fun_prop

theorem continuous_hemiGauge (s : ℝ) (hd : Continuous D) (hw : Continuous W)
    (hne : ∀ x, D x ≠ 0) : Continuous fun x => hemiGauge s (D x) (W x) := by
  have hn : ∀ x, ‖D x‖ ≠ 0 := fun x => norm_ne_zero_iff.mpr (hne x)
  have hb := continuous_blackboard.comp hd
  have hs := continuous_crossBoard.comp hd
  change Continuous (fun x => blackboard (D x)) at hb
  change Continuous (fun x => crossBoard (D x)) at hs
  unfold hemiGauge pair
  have hn₂ : ∀ x, ‖D x‖ ^ 2 ≠ 0 := fun x => pow_ne_zero _ (hn x)
  fun_prop (disch := assumption)

theorem normalCoord_mul_hemiCut (hd : Nonvertical d) (s : ℝ) (w : E3) :
    normalCoord d w * hemiCut s d = hemiGauge s d w := by
  apply Complex.ext <;>
    simp only [Complex.mul_re,Complex.mul_im,normalCoord_re,normalCoord_im,quarterTurn,
      real_inner_smul_left,hemiCut,hemiGauge,pair_re,pair_im] <;>
      field_simp [hd.ne,hd.norm_ne]
  · ring_nf
    rw [norm_sq_E3]
    simp [inner_E3,blackboard,crossBoard,xySq]
    ring
  · ring_nf
    rw [norm_sq_E3]
    simp [inner_E3,blackboard,crossBoard,xySq]
    ring

theorem hemiCut_mem (hd : Nonvertical d) (hs : 0 ≤ s * d 1) :
    hemiCut s d ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff,hemiCut,pair_re]
  exact Or.inl (add_pos_of_pos_of_nonneg hd (mul_nonneg hs (norm_nonneg _)))

theorem hemiGauge_ne (ht : LinearIndependent ℝ ![d,w]) (hs : s ≠ 0)
    (h : 0 ≤ s * d 1) : hemiGauge s d w ≠ 0 := by
  by_cases hd : Nonvertical d
  · rw [← normalCoord_mul_hemiCut hd]
    exact mul_ne_zero ((transverse_iff hd).mp ht) (Complex.slitPlane_ne_zero (hemiCut_mem hd h))
  rw [nonvertical_iff,not_or,not_ne_iff,not_ne_iff] at hd
  obtain ⟨hx,hy⟩ := hd
  have hd : d ≠ 0 := ht.ne_zero 0
  have hz : d 2 ≠ 0 := by
    intro hz
    exact hd (by ext j; fin_cases j <;> simp [hx,hy,hz])
  intro he
  have h₀ := congrArg Complex.re he
  have h₁ := congrArg Complex.im he
  simp only [hemiGauge,pair_re,pair_im,Complex.zero_re,Complex.zero_im] at h₀ h₁
  have hw₀ : w 0 = 0 := by
    simpa [inner_E3,blackboard,hx,hy,hz,hs,norm_ne_zero_iff.mpr hd] using h₀
  have hw₁ : w 1 = 0 := by
    simpa [inner_E3,crossBoard,xySq,hx,hy,hz,hs,norm_ne_zero_iff.mpr hd] using h₁
  have hw₂ : w 2 ≠ 0 := by
    intro hw₂
    exact (show w ≠ 0 from ht.ne_zero 1) (by ext j; fin_cases j <;> simp [hw₀,hw₁,hw₂])
  apply (linearIndependent_fin2.mp ht).2 (d 2 / w 2)
  change (d 2 / w 2) • w = d
  ext j
  fin_cases j <;> simp [hx,hy,hw₀,hw₁,hw₂]

theorem horizontal_pairs_ne (hd : d ≠ 0) (hy : d 1 = 0) :
    pair (d 0) (d 2) ≠ 0 ∧ pair (d 0) (-d 2) ≠ 0 := by
  constructor <;> intro h <;> apply hd <;>
    have hx : d 0 = 0 := by simpa using congrArg Complex.re h
  all_goals
    have hz : d 2 = 0 := by simpa using congrArg Complex.im h
    ext i
    fin_cases i <;> simp [hx,hy,hz]

theorem horizontalRatio_ne (hd : d ≠ 0) (hy : d 1 = 0) : horizontalRatio d ≠ 0 :=
  div_ne_zero (horizontal_pairs_ne hd hy).1 (horizontal_pairs_ne hd hy).2

theorem continuous_horizontalRatio (hd : Continuous D) (hne : ∀ x, D x ≠ 0)
    (hy : ∀ x, D x 1 = 0) : Continuous fun x => horizontalRatio (D x) := by
  unfold horizontalRatio
  exact (Continuous.div (by unfold pair; fun_prop) (by unfold pair; fun_prop)
    (fun x => (horizontal_pairs_ne (hne x) (hy x)).2))

theorem horizontalRatio_cut (hd : d ≠ 0) (hy : d 1 = 0) :
    horizontalRatio d * hemiCut 1 d = hemiCut (-1) d := by
  have hn := (horizontal_pairs_ne hd hy).2
  rw [horizontalRatio,div_mul_eq_mul_div,(div_eq_iff hn)]
  apply Complex.ext <;>
    simp only [Complex.mul_re,Complex.mul_im,hemiCut,pair_re,pair_im,xySq,hy] <;> ring

theorem exp_principalRatio (hd : Nonvertical d) (hy : d 1 = 0) :
    Complex.exp (principalRatio d) = horizontalRatio d := by
  have hn (s : ℝ) := Complex.slitPlane_ne_zero (hemiCut_mem hd (s := s) (by simp [hy]))
  rw [principalRatio,Complex.exp_sub,Complex.exp_log (hn _),Complex.exp_log (hn _)]
  exact (div_eq_iff (hn _)).mpr (horizontalRatio_cut hd.ne_zero hy).symm

theorem horizontalRatio_gauge (hd : d ≠ 0) (hy : d 1 = 0) (w : E3) :
    horizontalRatio d * hemiGauge 1 d w = hemiGauge (-1) d w := by
  by_cases hx : d 0 = 0
  · have hz : d 2 ≠ 0 := by
      intro hz
      exact hd (by ext i; fin_cases i <;> simp [hx,hy,hz])
    have he : horizontalRatio d = -1 := by
      rw [horizontalRatio,div_eq_iff (horizontal_pairs_ne hd hy).2]
      simp [pair,hx]
    rw [he,neg_one_mul]
    apply Complex.ext <;>
      simp [hemiGauge,inner_E3,blackboard,crossBoard,xySq,hx,hy] <;> ring
  · have hn : Nonvertical d := nonvertical_iff.mpr (Or.inl hx)
    rw [← normalCoord_mul_hemiCut hn,← normalCoord_mul_hemiCut hn,mul_left_comm,
      horizontalRatio_cut hd hy]

end LeanK6.Divisibility.FramingMotion
