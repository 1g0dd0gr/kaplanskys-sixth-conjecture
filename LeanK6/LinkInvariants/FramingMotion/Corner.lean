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

public import LeanK6.LinkInvariants.FramingMotion.Branches
public import LeanK6.LinkInvariants.Regularization.Height

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function
open LeanK6.Divisibility.Regularization (ratio_mem linear_root)
open Complex (I)

def horizontalTime (a b : E3) : ℝ := a 1 / (a 1 - b 1)

def horizontal (a b : E3) : E3 := blend a b (horizontalTime a b)

def positive (x : ℝ) : ℤ := if 0 < x then 1 else 0

def sign (x : ℝ) : ℤ := if 0 < x then 1 else -1

def cornerCount (a b : E3) : ℤ :=
  if a 1 * b 1 < 0 then sign (b 1) * positive (horizontal a b 0 * horizontal a b 2) else 0

variable {c : ℝ → ℝ} {a b : E3} {s t u : ℝ} {p : ℝ → ℂ}

theorem blend_apply (a b : E3) (u : ℝ) (j : Fin 3) :
    blend a b u j = (1-u) * a j + u * b j := by simp [blend]

theorem horizontalTime_mem (h : a 1 * b 1 < 0) : horizontalTime a b ∈ Icc (0 : ℝ) 1 :=
  Ioo_subset_Icc_self (ratio_mem h)

theorem horizontal_y (ha : a 1 ≠ 0) (hb : b 1 ≠ 0) (h : a 1 * b 1 < 0) :
    horizontal a b 1 = 0 := by
  rw [horizontal, blend_apply]
  exact (linear_root ha hb (horizontalTime_mem h)).mpr ⟨h,rfl⟩

theorem horizontal_x (h : detXY a b ≠ 0) (ha : a 1 ≠ 0) (hb : b 1 ≠ 0)
    (hm : a 1 * b 1 < 0) : horizontal a b 0 ≠ 0 :=
  (nonvertical_iff.mp (blend_nonvertical h _)).resolve_right
    (not_ne_iff.mpr (horizontal_y ha hb hm))

theorem upper_on_blend (hp : Continuous p)
    (he : ∀ u ∈ Icc (0 : ℝ) 1, Complex.exp (p u) = cut c (blend a b u))
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hy : ∀ u ∈ Icc s t, blend a b u 1 ≤ 0) : offset (-I) (p t) = offset (-I) (p s) := by
  apply upper_stable hp hst
  intro u hu
  rw [he u ⟨hs.trans hu.1, hu.2.trans ht⟩, cut_im]
  exact mul_nonneg (neg_nonneg.mpr (hy u hu)) (norm_nonneg _)

theorem lower_on_blend (hp : Continuous p)
    (he : ∀ u ∈ Icc (0 : ℝ) 1, Complex.exp (p u) = cut c (blend a b u))
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hy : ∀ u ∈ Icc s t, 0 ≤ blend a b u 1) : offset I (p t) = offset I (p s) := by
  apply lower_stable hp hst
  intro u hu
  rw [he u ⟨hs.trans hu.1, hu.2.trans ht⟩, cut_im]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hy u hu)) (norm_nonneg _)

theorem corner_residue (ha : a 1 ≠ 0) (hb : b 1 ≠ 0)
    (hg : ∀ u ∈ Icc (0 : ℝ) 1, Admissible c (blend a b u))
    (hp : Continuous p)
    (he : ∀ u ∈ Icc (0 : ℝ) 1, Complex.exp (p u) = cut c (blend a b u)) :
    residue (b 1) (p 1) - residue (a 1) (p 0) = logTurn (cornerCount a b) := by
  unfold residue cornerCount
  by_cases h : a 1 * b 1 < 0
  · rw [ite_eq_left h]
    have hm := horizontalTime_mem h
    have hy := horizontal_y ha hb h
    have ht := he _ hm
    change Complex.exp (p (horizontalTime a b)) = cut c (horizontal a b) at ht
    have hi : (Complex.exp (p (horizontalTime a b))).im = 0 := by rw [ht, cut_im,hy]; simp
    have hj := offset_jump hi
    simp only [ht, cut_re_sign (d := horizontal a b) (hg _ hm) hy] at hj
    rw [horizontal, blend_apply] at hy
    rcases mul_neg_iff.mp h with ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · have h₁ := lower_on_blend hp he le_rfl hm.1 hm.2 (by
        intro u hu
        rw [blend_apply]
        linarith only [hy, mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr (hb'.le.trans ha'.le))])
      have h₂ := upper_on_blend hp he hm.1 hm.2 le_rfl (by
        intro u hu
        rw [blend_apply]
        linarith only [hy, mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr (hb'.le.trans ha'.le))])
      rw [ite_eq_left hb',ite_eq_right (not_lt.mpr ha'.le),h₂,← h₁,
        ← neg_sub, hj,sign,ite_eq_right (not_lt.mpr hb'.le),neg_one_mul]
      simp [logTurn,positive]
    · have h₁ := upper_on_blend hp he le_rfl hm.1 hm.2 (by
        intro u hu
        rw [blend_apply]
        linarith only [hy, mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr (ha'.le.trans hb'.le))])
      have h₂ := lower_on_blend hp he hm.1 hm.2 le_rfl (by
        intro u hu
        rw [blend_apply]
        linarith only [hy, mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr (ha'.le.trans hb'.le))])
      rw [ite_eq_right (not_lt.mpr hb'.le),ite_eq_left ha',h₂,← h₁,
        hj,sign,ite_eq_left hb',one_mul]
      rfl
  · rw [ite_eq_right h,show logTurn 0 = 0 by simp [logTurn],sub_eq_zero]
    have hm := lt_of_le_of_ne (not_lt.mp h) (Ne.symm (mul_ne_zero ha hb))
    rcases mul_pos_iff.mp hm with ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · rw [ite_eq_right (not_lt.mpr ha'.le),ite_eq_right (not_lt.mpr hb'.le)]
      apply lower_on_blend hp he le_rfl zero_le_one le_rfl
      intro u hu
      rw [blend_apply]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) ha'.le) (mul_nonneg hu.1 hb'.le)
    · rw [ite_eq_left ha',ite_eq_left hb']
      apply upper_on_blend hp he le_rfl zero_le_one le_rfl
      intro u hu
      rw [blend_apply]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.2) ha'.le)
        (mul_nonpos_of_nonneg_of_nonpos hu.1 hb'.le)

end LeanK6.Divisibility.FramingMotion
