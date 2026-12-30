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
public import LeanK6.LinkInvariants.Embeddings.Projection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing
open LeanK6.Divisibility.Spatial LeanK6.Divisibility.LinkPosition Set Function

variable {n : ℕ} [NeZero n]

def slopeGap (v : Fin n → E3) (i : Fin n) (j : Fin 3) : ℝ :=
  velocity v i j / velocity v i 1 - velocity v (i-1) j / velocity v (i-1) 1

def slopeChange (v w : Fin n → E3) (i : Fin n) : ℤ :=
  if extremum v i then
    sign (velocity v i 1) * polarity (slopeGap v i 2) *
      (positive (slopeGap v i 0) - positive (slopeGap w i 0))
  else 0

variable {v w : Fin n → E3} {i : Fin n}

theorem horizontal_slope {a b : E3} (ha : a 1 ≠ 0) (hb : b 1 ≠ 0)
    (he : a 1 * b 1 < 0) (j : Fin 3) :
    horizontal a b j = (a 1 * b 1 / (a 1 - b 1)) * (b j / b 1 - a j / a 1) := by
  have hn : a 1 - b 1 ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    rw [h] at he
    exact not_lt.mpr (mul_self_nonneg _) he
  rw [horizontal,blend_apply,horizontalTime]
  field_simp
  ring

theorem slope_factor (hf : NoFlat v) (he : extremum v i) :
    ∃ r : ℝ, r ≠ 0 ∧ ∀ j, horizontalAt v i j = r * slopeGap v i j := by
  refine ⟨_,?_,horizontal_slope (hf.ne (i-1)) (hf.ne i) he⟩
  apply div_ne_zero (mul_ne_zero (hf.ne _) (hf.ne _))
  rw [sub_ne_zero]
  intro h
  unfold extremum at he
  rw [h] at he
  exact not_lt.mpr (mul_self_nonneg _) he

theorem turn_slope (hf : NoFlat v) (i : Fin n) :
    turn v i = if extremum v i then
      sign (velocity v i 1) * positive (slopeGap v i 0 * slopeGap v i 2)
    else 0 := by
  rw [turn_eq]
  split
  · next he =>
      obtain ⟨r,hr,heq⟩ := slope_factor hf he
      rw [heq,heq,mul_mul_mul_comm,← sq]
      simp [positive, mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hr)]
  · rfl

theorem slopeGap_ne (hr : ProjectedRegular v) (hf : NoFlat v) (he : extremum v i) :
    slopeGap v i 0 ≠ 0 := by
  obtain ⟨r,_,h⟩ := slope_factor hf he
  exact fun hz => horizontalAt_x hr hf he (by rw [h,hz,mul_zero])

theorem slopeGap_of_fixed {j : Fin 3} (hy : ∀ k, w k 1 = v k 1)
    (hj : ∀ k, w k j = v k j) (i : Fin n) :
    slopeGap w i j = slopeGap v i j := by
  simp only [slopeGap,velocity_of_fixed hy,velocity_of_fixed hj]

theorem cornerChange_eq_slopeChange (hy : ∀ k, w k 1 = v k 1) (hz : ∀ k, w k 2 = v k 2)
    (hr : ProjectedRegular v) (hs : ProjectedRegular w) (hf : NoFlat v) (i : Fin n) :
    cornerChange v w i = slopeChange v w i := by
  rw [← turn_sub_turn hy hz hr hs hf, turn_slope hf, turn_slope (hf.of_fixed hy)]
  simp only [slopeChange,extremum_of_fixed hy,velocity_of_fixed hy,slopeGap_of_fixed hy hz]
  by_cases he : extremum v i
  · have he' := (extremum_of_fixed hy i).mpr he
    rw [ite_eq_left he,ite_eq_left he,ite_eq_left he,← mul_sub,
      positive_mul_sub (slopeGap_ne hr hf he) (slopeGap_ne hs (hf.of_fixed hy) he'),mul_assoc]
  · simp [he]

theorem change_slopes {V W : unitInterval → Fin n → E3} {s r : unitInterval}
    (hv : Continuous V) (hw : Continuous W)
    (ht : ∀ u t, LinearIndependent ℝ ![roundedDirection (V u) t, roundedField (W u) t])
    (hy : ∀ u k, V u k 1 = V s k 1) (hz : ∀ u k, V u k 2 = V s k 2)
    (hr : ProjectedRegular (V s)) (hs : ProjectedRegular (V r)) (hf : NoFlat (V s)) :
    correction (roundedDirection (V r)) (roundedField (W r)) -
    correction (roundedDirection (V s)) (roundedField (W s)) =
      ∑ k, slopeChange (V s) (V r) k := by
  rw [change_rounded hv hw ht hy hz hr hs hf]
  exact Finset.sum_congr rfl fun k _ => cornerChange_eq_slopeChange (hy r) (hz r) hr hs hf k

variable {C : Type*} {V : C → Fin n → E3}

theorem noFlat_xyRegular (hr : xyRegular V) (hn : 3 ≤ n) (c : C) : NoFlat (V c) := by
  intro k
  have h : Regular (xCoord V) (yCoord V) := hr
  exact (h.inj.ne ((cycle_noShort C hn).step (c,k))).symm

theorem velocity_div_eq (V : C → Fin n → E3) (c : C) (i : Fin n) (j : Fin 3) :
    velocity (V c) i j / velocity (V c) i 1 =
    edgeSlope (cycle C n) (fun p => V p.1 p.2 j) (yCoord V) (c,i) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [velocity, PiLp.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hn]
  rfl

theorem slopeGap_x (V : C → Fin n → E3) (c : C) (i : Fin n) :
    slopeGap (V c) i 0 =
      edgeSlope (cycle C n) (xCoord V) (yCoord V) (c,i) -
      edgeSlope (cycle C n) (xCoord V) (yCoord V) (c,i-1) := by
  rw [slopeGap,velocity_div_eq,velocity_div_eq]
  rfl

theorem slopeGap_z (V : C → Fin n → E3) (c : C) (i : Fin n) :
    slopeGap (V c) i 2 =
      edgeSlope (cycle C n) (zCoord V) (yCoord V) (c,i) -
      edgeSlope (cycle C n) (zCoord V) (yCoord V) (c,i-1) := by
  rw [slopeGap,velocity_div_eq,velocity_div_eq]
  rfl

end LeanK6.Divisibility.FramingMotion
