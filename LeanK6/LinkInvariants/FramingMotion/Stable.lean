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

public import LeanK6.LinkInvariants.FramingMotion.Smooth

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function Filter Topology
open LeanK6.Divisibility.Regularization (ratio_mem)

variable {n : ℕ} [NeZero n]

def SameSign (x y : ℝ) : Prop := 0 < x*y

structure Stable (v w : Fin n → E3) : Prop where
  edge : ∀ k, SameSign (velocity v k 1) (velocity w k 1)
  slopes : ∀ k j, slopeGap v k j ≠ 0 → SameSign (slopeGap v k j) (slopeGap w k j)

def Unfolded (v : Fin n → E3) : Prop :=
  ∀ k, extremum v k → slopeGap v k 0 ≠ 0 ∨ slopeGap v k 2 ≠ 0

def relativeTurn (v w : Fin n → E3) (k : Fin n) : ℤ :=
  if extremum v k then
    sign (velocity v k 1) * positive (slopeGap w k 0 * slopeGap v k 2)
  else 0

variable {x y z : ℝ}

theorem SameSign.ne (h : SameSign x y) : y ≠ 0 := by
  intro e
  simp [SameSign,e] at h

theorem SameSign.symm (h : SameSign x y) : SameSign y x := by
  simpa [SameSign,mul_comm] using h

theorem SameSign.trans (h : SameSign x y) (k : SameSign y z) : SameSign x z := by
  rcases mul_pos_iff.mp h with ⟨a,b⟩|⟨a,b⟩ <;>
    rcases mul_pos_iff.mp k with ⟨c,d⟩|⟨c,d⟩
  · exact mul_pos a d
  · exact (c.not_ge b.le).elim
  · exact (b.not_ge c.le).elim
  · exact mul_pos_of_neg_of_neg a d

theorem SameSign.iff (h : SameSign x y) : 0 < x ↔ 0 < y := by
  rcases mul_pos_iff.mp h with ⟨a,b⟩|⟨a,b⟩
  · exact iff_of_true a b
  · exact iff_of_false a.not_gt b.not_gt

theorem SameSign.sign_eq (h : SameSign x y) : sign x = sign y := by simp only [sign,h.iff]

theorem SameSign.positive_mul_eq (h : SameSign x y) (t : ℝ) :
    positive (t*x) = positive (t*y) := by
  by_cases ht : t = 0
  · simp [ht]
  have hs : SameSign (t*x) (t*y) := by
    rw [SameSign,mul_mul_mul_comm,← sq]
    exact mul_pos (sq_pos_of_ne_zero ht) h
  simp only [positive,hs.iff]

variable {v w u : Fin n → E3} {k : Fin n} {j : Fin 3}

theorem Stable.noFlat (h : Stable v w) : NoFlat w := by
  intro i e
  exact (h.edge i).ne (by simp [velocity,edgeVector,e])

theorem Stable.extremum (h : Stable v w) (k : Fin n) : extremum v k ↔ extremum w k := by
  have hs : SameSign (-(velocity v (k-1) 1 * velocity v k 1))
      (-(velocity w (k-1) 1 * velocity w k 1)) := by
    rw [SameSign,neg_mul_neg,mul_mul_mul_comm]
    exact mul_pos (h.edge _) (h.edge _)
  simpa only [LeanK6.Divisibility.FramingMotion.extremum,neg_pos] using hs.iff

theorem unfolded_of_transverse (hf : NoFlat v)
    (ht : ∀ t, LinearIndependent ℝ ![roundedDirection v t, roundedField w t]) :
    Unfolded v := by
  intro k he
  obtain ⟨r,_,hr⟩ := slope_factor hf he
  have hi := (rounded_corner v w k (horizontalTime_mem he)).1
  have hn : horizontalAt v k ≠ 0 := fun e =>
    (show roundedDirection v _ ≠ 0 from (ht _).ne_zero 0) (hi.trans e)
  by_contra! bad
  apply hn
  have hx : horizontalAt v k 0 = 0 := by rw [hr,bad.1,mul_zero]
  have hy : horizontalAt v k 1 = 0 := horizontal_y (hf.ne _) (hf.ne _) he
  have hz : horizontalAt v k 2 = 0 := by rw [hr,bad.2,mul_zero]
  ext i
  fin_cases i <;> simp [hx,hy,hz]

theorem horizontalAt_ne_of_gap (hf : NoFlat v) (he : extremum v k)
    (hg : slopeGap v k j ≠ 0) : horizontalAt v k j ≠ 0 := by
  obtain ⟨r,hr,h⟩ := slope_factor hf he
  rw [h]
  exact mul_ne_zero hr hg

theorem horizontalAt_factor (hf : NoFlat v) (he : extremum v k) :
    ∃ c : ℝ, 0 < c ∧ ∀ j, horizontalAt v k j = velocity v k 1 * c * slopeGap v k j := by
  refine ⟨_,(ratio_mem he).1,fun j => ?_⟩
  rw [horizontalAt,horizontal_slope (hf.ne _) (hf.ne _) he,slopeGap]
  ring

theorem positive_horizontal_mul (hf : NoFlat v) (hg : NoFlat w)
    (he : extremum v k) (hh : extremum w k)
    (hy : SameSign (velocity v k 1) (velocity w k 1)) :
    positive (horizontalAt v k 0 * horizontalAt w k 2) =
      positive (slopeGap v k 0 * slopeGap w k 2) := by
  obtain ⟨c,hc,ha⟩ := horizontalAt_factor hf he
  obtain ⟨r,hr,hb⟩ := horizontalAt_factor hg hh
  have hp : 0 < velocity v k 1 * c * (velocity w k 1 * r) := by
    rw [mul_mul_mul_comm]
    exact mul_pos hy (mul_pos hc hr)
  rw [ha,hb,mul_mul_mul_comm]
  simp only [positive,mul_pos_iff_of_pos_left hp]

theorem turn_relative (hs : Stable v w) (hr : Stable v u) (hu : Unfolded v)
    (hp : ProjectedRegular w) (hq : ProjectedRegular u) (k : Fin n) :
    cornerChange w u k = relativeTurn v w k - relativeTurn v u k := by
  simp only [cornerChange,relativeTurn,← hs.extremum,← (hs.edge k).sign_eq]
  by_cases he : extremum v k
  · have hw := (hs.extremum k).mp he
    have hu' := (hr.extremum k).mp he
    have hn := horizontalAt_x hp hs.noFlat hw
    have hm := horizontalAt_x hq hr.noFlat hu'
    rw [ite_eq_left he,ite_eq_left he,ite_eq_left he,mul_assoc,← positive_mul_sub hn hm,
      positive_horizontal_mul hs.noFlat hs.noFlat hw hw ((hs.edge k).symm.trans (hs.edge k)),
      positive_horizontal_mul hr.noFlat hs.noFlat hu' hw ((hr.edge k).symm.trans (hs.edge k)),
      ← mul_sub]
    by_cases hz : slopeGap v k 2 = 0
    · have hx := (hu k he).resolve_right (not_ne_iff.mpr hz)
      have h := (hs.slopes k 0 hx).symm.trans (hr.slopes k 0 hx)
      have hg (t : ℝ) : positive (slopeGap w k 0*t) = positive (slopeGap u k 0*t) := by
        rw [mul_comm,mul_comm _ t,h.positive_mul_eq]
      rw [hg,hg,sub_self,sub_self]
    · rw [(hs.slopes k 2 hz).positive_mul_eq,(hs.slopes k 2 hz).positive_mul_eq]
  · simp [he]

end LeanK6.Divisibility.FramingMotion
