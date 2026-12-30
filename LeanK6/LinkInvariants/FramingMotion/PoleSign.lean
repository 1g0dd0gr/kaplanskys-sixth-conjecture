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

public import LeanK6.LinkInvariants.FramingMotion.Angle

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function

local notation "J" => unitInterval

theorem halfTurn_arg {z : ℂ} (hx : z.re ≠ 0) (hy : z.im ≠ 0) :
    halfTurn z.arg = polarity z.im * (1 - positive z.re) := by
  rcases lt_or_gt_of_ne hx with hx | hx
  · have hm : Real.pi / 2 < |z.arg| := lt_of_not_ge (fun h =>
      not_le.mpr hx (Complex.abs_arg_le_pi_div_two_iff.mp h))
    rcases lt_or_gt_of_ne hy with hy | hy
    · rw [abs_of_neg (Complex.arg_neg_iff.mpr hy)] at hm
      have hi : halfTurn z.arg = -1 := by
        rw [halfTurn,Int.floor_eq_iff]
        push_cast
        constructor
        · rw [le_div_iff₀ Real.pi_pos]
          linarith [Complex.neg_pi_lt_arg z,Real.pi_pos]
        · rw [div_lt_iff₀ Real.pi_pos]
          linarith
      rw [hi]
      simp [positive,polarity,not_lt.mpr hx.le,not_lt.mpr hy.le,hy]
    · rw [abs_of_nonneg (Complex.arg_nonneg_iff.mpr hy.le)] at hm
      have hi : halfTurn z.arg = 1 := by
        rw [halfTurn,Int.floor_eq_iff]
        push_cast
        constructor
        · rw [le_div_iff₀ Real.pi_pos]
          linarith
        · rw [div_lt_iff₀ Real.pi_pos]
          linarith [Complex.arg_le_pi z,Real.pi_pos]
      rw [hi]
      simp [positive,polarity,not_lt.mpr hx.le,not_lt.mpr hy.le,hy]
  · have hm := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx))
    have hi : halfTurn z.arg = 0 := by
      rw [halfTurn,Int.floor_eq_iff]
      push_cast
      constructor
      · rw [le_div_iff₀ Real.pi_pos]
        linarith
      · rw [div_lt_iff₀ Real.pi_pos]
        linarith
    simp [hi,positive,hx]

theorem positive_path {f : J → ℝ} (hf : Continuous f) (hn : ∀ u, f u ≠ 0) (u : J) :
    positive (f u) = positive (f 0) := by
  have h := side_mul hf hn u
  by_cases he : 0 < f 0
  · simp [side,he] at h
    simp [positive,h,he]
  · simp [side,he] at h
    simp [positive,he,not_lt.mpr h.le]

theorem polarity_path {f : J → ℝ} (hf : Continuous f) (hn : ∀ u, f u ≠ 0) (u : J) :
    polarity (f u) = polarity (f 0) := by
  rw [polarity,polarity,positive_path hf hn,
    positive_path (f := fun u => -f u) hf.neg (fun u => neg_ne_zero.mpr (hn u)) u]

variable {D : J → E3}

theorem poleIndex_sign (hd : Continuous D) (hn : ∀ u, D u ≠ 0)
    (hy : ∀ u, D u 1 = 0) (h₀ : Nonvertical (D 0)) (h₁ : Nonvertical (D 1))
    (ha : (∀ u, D u 2 ≠ 0) ∨ (∀ u, D u 0 ≠ 0)) :
    poleIndex D = polarity (D 0 2) * (positive (D 0 0) - positive (D 1 0)) := by
  rcases ha with hz | hx
  · have hL : Continuous (fun u => Complex.log (phase (D u))) :=
      (continuous_phase hd).clog (fun u => Complex.mem_slitPlane_iff.mpr
        (Or.inr (by simp [phase,hz u])))
    have he (u : J) := Complex.exp_log (show phase (D u) ≠ 0 from
      (horizontal_pairs_ne (hn u) (hy u)).1)
    have hx (u : J) (h : Nonvertical (D u)) : (phase (D u)).re ≠ 0 := by
      rw [phase,pair_re]
      exact (nonvertical_iff.mp h).resolve_right (not_ne_iff.mpr (hy u))
    have hi (u : J) : (phase (D u)).im ≠ 0 := by simp [phase,hz u]
    rw [poleIndex_eq_halfTurn hd hn hy h₀ h₁ hL he,Complex.log_im,Complex.log_im,
      halfTurn_arg (hx 1 h₁) (hi 1),halfTurn_arg (hx 0 h₀) (hi 0)]
    simp only [phase,pair_im,pair_re]
    rw [polarity_path (f := fun u => D u 2) (by fun_prop) hz 1]
    ring
  · rw [poleIndex_zero hd hy (fun u => nonvertical_iff.mpr (Or.inl (hx u))),
      positive_path (f := fun u => D u 0) (by fun_prop) hx 1,sub_self,mul_zero]

variable {n : ℕ} [NeZero n] {V : J → Fin n → E3} {W : J → ℝ → E3} {k : Fin n}

theorem extremum_path (hv : Continuous V) (hf : ∀ u, NoFlat (V u))
    (he : extremum (V 0) k) (u : J) : extremum (V u) k := by
  have h (i : Fin n) : Continuous (fun u => velocity (V u) i 1) := by
    have hi := continuous_velocity hv i
    fun_prop
  exact mul_neg_path (h _) (h _) (fun u => (hf u).ne _) (fun u => (hf u).ne _) he u

theorem continuous_horizontalAt (hv : Continuous V) (hf : ∀ u, NoFlat (V u))
    (he : extremum (V 0) k) : Continuous fun u => horizontalAt (V u) k := by
  have ha := continuous_velocity hv (k-1)
  have hb := continuous_velocity hv k
  have hr := continuous_horizontalTime ha hb (extremum_path hv hf he)
  unfold horizontalAt horizontal blend
  fun_prop

theorem horizontalAt_y (hf : ∀ u, NoFlat (V u)) (hv : Continuous V)
    (he : extremum (V 0) k) (u : J) : horizontalAt (V u) k 1 = 0 :=
  horizontal_y ((hf u).ne _) ((hf u).ne _) (extremum_path hv hf he u)

theorem Motion.horizontalAt_ne (h : Motion (fun u => roundedDirection (V u)) W)
    (hv : Continuous V) (hf : ∀ u, NoFlat (V u)) (he : extremum (V 0) k) (u : J) :
    horizontalAt (V u) k ≠ 0 := by
  have hm := horizontalTime_mem (extremum_path hv hf he u)
  have hi := (rounded_corner (V u) (V u) k hm).1
  exact fun e => h.direction_ne u _ (hi.trans e)

theorem Motion.poleChange_eq (h : Motion (fun u => roundedDirection (V u)) W)
    (hv : Continuous V) (hf : ∀ u, NoFlat (V u))
    (hr₀ : ProjectedRegular (V 0)) (hr₁ : ProjectedRegular (V 1))
    (ha : extremum (V 0) k → (∀ u, horizontalAt (V u) k 2 ≠ 0) ∨
      (∀ u, horizontalAt (V u) k 0 ≠ 0)) :
    poleChange V k = cornerChange (V 0) (V 1) k := by
  unfold poleChange cornerChange
  split
  · next he =>
      have hx (u : J) (hr : ProjectedRegular (V u)) : Nonvertical (horizontalAt (V u) k) :=
        blend_nonvertical (hr.corner k) _
      rw [poleIndex_sign (continuous_horizontalAt hv hf he) (h.horizontalAt_ne hv hf he)
        (horizontalAt_y hf hv he) (hx _ hr₀) (hx _ hr₁) (ha he),mul_assoc]
  · rfl

theorem Motion.change_signed (h : Motion (fun u => roundedDirection (V u)) W)
    (hv : Continuous V) (hf : ∀ u, NoFlat (V u))
    (hr₀ : ProjectedRegular (V 0)) (hr₁ : ProjectedRegular (V 1))
    (ha : ∀ k, extremum (V 0) k → (∀ u, horizontalAt (V u) k 2 ≠ 0) ∨
      (∀ u, horizontalAt (V u) k 0 ≠ 0)) :
    correction (roundedDirection (V 1)) (W 1) - correction (roundedDirection (V 0)) (W 0) =
      ∑ k, cornerChange (V 0) (V 1) k := by
  rw [h.change_general hv hf hr₀ hr₁]
  exact Finset.sum_congr rfl fun k _ => h.poleChange_eq hv hf hr₀ hr₁ (ha k)

end LeanK6.Divisibility.FramingMotion
