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

public import LeanK6.LinkInvariants.Framing.Tangent
public import LeanK6.LinkInvariants.AmbientIsotopy.Sphere

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Framing

open LeanK6.Divisibility.LinkApprox Function Set Filter Topology

def pause (n : ℕ) (t : ℝ) : ℝ :=
  ((cell n t : ℝ) + edgeTime (Int.fract (n * t))) / n

theorem continuous_pause (n : ℕ) : Continuous (pause n) := by
  let d (x : ℝ) := edgeTime x - x
  have hd : Continuous d := by unfold d edgeTime; fun_prop
  have hc := hd.continuousOn.comp_fract'' (by simp [d])
  have he : pause n = (fun t => (n * t + d (Int.fract (n * t))) / (n : ℝ)) := by
    funext t
    unfold pause d cell
    congr 1
    linarith only [Int.fract_add_floor (n * t)]
  rw [he]
  have h : Continuous (fun t : ℝ => n * t) := continuous_const.mul continuous_id
  exact (h.add (hc.comp h)).div_const _

theorem monotone_pause (n : ℕ) : Monotone (pause n) := by
  intro s t hst
  unfold pause
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  rcases (cell_mono n hst).eq_or_lt with he | hl
  · have h : Int.fract (n * s) ≤ Int.fract (n * t) := by
      unfold cell at he
      rw [Int.fract, Int.fract, he]
      exact sub_le_sub (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)) le_rfl
    rw [he]
    exact add_le_add_right (max_le_max le_rfl (by linarith)) _
  · have h : (cell n s : ℝ) + 1 ≤ (cell n t : ℝ) := by
      exact_mod_cast (show cell n s + 1 ≤ cell n t from hl)
    have hs := edgeTime_maps (show Int.fract (n * s) ∈ Icc (0 : ℝ) 1 from
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
    have ht := edgeTime_maps (show Int.fract (n * t) ∈ Icc (0 : ℝ) 1 from
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
    linarith only [h, hs.2, ht.1]

variable {n : ℕ} [NeZero n]

theorem pause_add_one (n : ℕ) [NeZero n] (t : ℝ) :
    pause n (t + 1) = pause n t + 1 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have he : n * (t + 1) = n * t + ((n : ℤ) : ℝ) := by
    rw [mul_add, mul_one, Int.cast_natCast]
  unfold pause cell
  rw [he, Int.floor_add_intCast, Int.fract_add_intCast, Int.cast_add, Int.cast_natCast,
    add_right_comm, add_div, div_self hn]

theorem surjective_pause (n : ℕ) [NeZero n] : Surjective (pause n) := by
  intro t
  let k := cell n t
  let r := (1 + Int.fract (n * t)) / 2
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hs : ⌊(k : ℝ) + r⌋ = k := Int.floor_eq_iff.mpr
    ⟨by unfold r; linarith [Int.fract_nonneg (n * t)],
      by unfold r; linarith [Int.fract_lt_one (n * t)]⟩
  have he : Int.fract ((k : ℝ) + r) = r := by rw [Int.fract, hs, add_sub_cancel_left]
  have hr : edgeTime r = Int.fract (n * t) := by
    rw [edgeTime, show 2 * r - 1 = Int.fract (n * t) by unfold r; ring,
      max_eq_right (Int.fract_nonneg _)]
  refine ⟨((k : ℝ) + r) / n, ?_⟩
  rw [pause, cell, mul_div_cancel₀ _ hn, hs, he, hr, add_comm]
  unfold k cell
  rw [Int.fract_add_floor]
  field_simp

theorem roundedField_pause {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin n → E) (t : ℝ) :
    roundedField v t = polygonFin v (pause n t) := by
  rw [roundedField_cell, polygonFin, pause, polygon_edge _ (NeZero.pos n) _
    (edgeTime_maps ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)]

def roundedBand (S : Stereo) (v w : Fin n → E3) (t a : ℝ) : E4 :=
  S.back (ribbon (roundedField v) (roundedField w) t a)

@[simp] theorem roundedBand_zero (S : Stereo) (v w : Fin n → E3) (t : ℝ) :
    roundedBand S v w t 0 = (polygonPair S v w t).1 := by
  simp [roundedBand, ribbon, polygonPair, liftPair]

theorem roundedBand_derivative (S : Stereo) (v w : Fin n → E3) (t : ℝ) :
    HasDerivAt (roundedBand S v w t) (polygonPair S v w t).2.2 0 := by
  let x := roundedField v t
  let b := roundedField w t
  have hd : HasDerivAt (fun a : ℝ => x + a • b) b 0 := by
    simpa only [zero_add, one_smul] using
      (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const b)
  have hc := (S.hasFDerivAt_back (x + (0 : ℝ) • b)).comp_hasDerivAt 0 hd
  rw [zero_smul, add_zero] at hc
  exact hc

theorem roundedBand_pause (S : Stereo) (v w : Fin n → E3) (t a : ℝ) :
    roundedBand S v w t a = S.back (ribbon (polygonFin v) (polygonFin w) (pause n t) a) := by
  rw [roundedBand, ribbon, roundedField_pause, roundedField_pause, ribbon]

variable {C : Type*} {L : SphereLink C} (F : SphereFraming L) (S : Stereo) (h : L.Avoids S)
  {v w : C → Fin n → E3} {δ : ℝ} {A : AmbientIsotopy S3}

theorem realizes_roundedBand (ha : F.RealizedBy S h v w δ A)
    (i : C) (s : ℝ) (a : Icc (-δ) δ) :
    (A.flow 1 (S.toSphere (ribbon ((L.project S h).curve i) ((F.project S h).vector i)
      (pause n s) a)) : E4) = roundedBand S (v i) (w i) s a := by
  rw [F.realizes_band S h v w δ ha, Set.Icc.coe_one, deformFin_one, deformFin_one,
    roundedBand_pause]
  rfl

end LeanK6.Divisibility.Framing
