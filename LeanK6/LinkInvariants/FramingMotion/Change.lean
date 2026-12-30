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

public import LeanK6.LinkInvariants.FramingMotion.Moving

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function

def polarity (x : ℝ) : ℤ := positive x - positive (-x)

theorem positive_mul_sub {x x' : ℝ} (hx : x ≠ 0) (hx' : x' ≠ 0) (z : ℝ) :
    positive (x * z) - positive (x' * z) = polarity z * (positive x - positive x') := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have h (y : ℝ) (hy : y ≠ 0) : positive (y*z) = 1 - positive y := by
      rcases lt_or_gt_of_ne hy with hy | hy
      · simp [positive, mul_pos_of_neg_of_neg hy hz, not_lt.mpr hy.le]
      · simp [positive, not_lt.mpr (mul_neg_of_pos_of_neg hy hz).le,hy]
    rw [h x hx,h x' hx']
    simp only [polarity,positive,neg_pos.mpr hz,not_lt.mpr hz.le,↓reduceIte]
    ring
  · simp [polarity,positive]
  · have h (y : ℝ) : positive (y*z) = positive y := by
      simp [positive, mul_pos_iff_of_pos_right hz]
    rw [h, h]
    simp [polarity,positive,hz,not_lt.mpr (neg_nonpos.mpr hz.le)]

variable {n : ℕ} [NeZero n]

def extremum (v : Fin n → E3) (i : Fin n) : Prop :=
  velocity v (i-1) 1 * velocity v i 1 < 0

instance (v : Fin n → E3) (i : Fin n) : Decidable (extremum v i) :=
  inferInstanceAs (Decidable (velocity v (i-1) 1 * velocity v i 1 < 0))

def cornerChange (v w : Fin n → E3) (i : Fin n) : ℤ :=
  if extremum v i then
    sign (velocity v i 1) * polarity (horizontalAt v i 2) *
      (positive (horizontalAt v i 0) - positive (horizontalAt w i 0))
  else 0

variable {v w : Fin n → E3}

theorem extremum_of_fixed (hy : ∀ k, w k 1 = v k 1) (i : Fin n) :
    extremum w i ↔ extremum v i := by
  simp only [extremum,velocity_of_fixed hy]

theorem horizontalAt_x (hr : ProjectedRegular v) (hf : NoFlat v)
    {i : Fin n} (he : extremum v i) : horizontalAt v i 0 ≠ 0 :=
  horizontal_x (hr.corner i) (hf.ne _) (hf.ne _) he

theorem turn_eq (v : Fin n → E3) (i : Fin n) :
    turn v i = if extremum v i then
      sign (velocity v i 1) * positive (horizontalAt v i 0 * horizontalAt v i 2)
    else 0 := rfl

theorem turn_sub_turn (hy : ∀ k, w k 1 = v k 1) (hz : ∀ k, w k 2 = v k 2)
    (hr : ProjectedRegular v) (hs : ProjectedRegular w) (hf : NoFlat v) (i : Fin n) :
    turn v i - turn w i = cornerChange v w i := by
  simp only [turn_eq,cornerChange,extremum_of_fixed hy,velocity_of_fixed hy,
    horizontalAt_of_fixed hy hz]
  by_cases he : extremum v i
  · have he' := (extremum_of_fixed hy i).mpr he
    rw [ite_eq_left he,ite_eq_left he,ite_eq_left he,← mul_sub,
      positive_mul_sub (horizontalAt_x hr hf he) (horizontalAt_x hs (hf.of_fixed hy) he'),mul_assoc]
  · simp [he]

theorem cornerChange_vanish (v w : Fin n → E3) (i : Fin n)
    (h : ¬ extremum v i ∨ horizontalAt v i 2 = 0 ∨
      (0 < horizontalAt v i 0 ↔ 0 < horizontalAt w i 0)) :
    cornerChange v w i = 0 := by
  rcases h with h|h|h
  · simp [cornerChange,h]
  · simp [cornerChange,h,polarity]
  · simp [cornerChange,positive,h]

variable {D F : unitInterval → ℝ → E3} {V W : unitInterval → Fin n → E3}
variable {s r : unitInterval}

theorem Motion.change_vertices (h : Motion (fun u => roundedDirection (V u)) F)
    (hy : ∀ u k, V u k 1 = V s k 1) (hz : ∀ u k, V u k 2 = V s k 2)
    (hr : ProjectedRegular (V s)) (hs : ProjectedRegular (V r)) (hf : NoFlat (V s)) :
    correction (roundedDirection (V r)) (F r) - correction (roundedDirection (V s)) (F s) =
      ∑ k, cornerChange (V s) (V r) k := by
  rw [h.change_fixed_yz (s := s) (r := r) (fun u => direction_of_fixed (hy u))
    (fun u => direction_of_fixed (hz u)) rfl rfl hr hs hf (hf.of_fixed (hy r))]
  exact Finset.sum_congr rfl (fun k _ => turn_sub_turn (hy r) (hz r) hr hs hf k)

theorem change_rounded (hv : Continuous V) (hw : Continuous W)
    (ht : ∀ u t, LinearIndependent ℝ ![roundedDirection (V u) t, roundedField (W u) t])
    (hy : ∀ u k, V u k 1 = V s k 1) (hz : ∀ u k, V u k 2 = V s k 2)
    (hr : ProjectedRegular (V s)) (hs : ProjectedRegular (V r)) (hf : NoFlat (V s)) :
    correction (roundedDirection (V r)) (roundedField (W r)) -
    correction (roundedDirection (V s)) (roundedField (W s)) =
      ∑ k, cornerChange (V s) (V r) k :=
  (rounded_motion hv hw ht).change_vertices hy hz hr hs hf

theorem change_rounded_zero (hv : Continuous V) (hw : Continuous W)
    (ht : ∀ u t, LinearIndependent ℝ ![roundedDirection (V u) t, roundedField (W u) t])
    (hy : ∀ u k, V u k 1 = V s k 1) (hz : ∀ u k, V u k 2 = V s k 2)
    (hr : ProjectedRegular (V s)) (hs : ProjectedRegular (V r)) (hf : NoFlat (V s))
    (he : ∀ i, extremum (V s) i → horizontalAt (V s) i 2 ≠ 0 →
      (0 < horizontalAt (V s) i 0 ↔ 0 < horizontalAt (V r) i 0)) :
    correction (roundedDirection (V r)) (roundedField (W r)) =
      correction (roundedDirection (V s)) (roundedField (W s)) := by
  rw [← sub_eq_zero,change_rounded hv hw ht hy hz hr hs hf]
  apply Finset.sum_eq_zero
  intro i _
  apply cornerChange_vanish
  by_cases h : extremum (V s) i
  · exact Or.inr (or_iff_not_imp_left.mpr (he i h))
  · exact Or.inl h

end LeanK6.Divisibility.FramingMotion
