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

public import LeanK6.LinkInvariants.FramingMotion.Gauge

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function
open Complex (I)

def branch (a z : ℂ) := Complex.log (a * z) - Complex.log a

def offset (a p : ℂ) := p - branch a (Complex.exp p)

def residue (y : ℝ) (p : ℂ) := offset (if y < 0 then -I else I) p

theorem exp_branch {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0) : Complex.exp (branch a z) = z := by
  rw [branch, Complex.exp_sub, Complex.exp_log (mul_ne_zero ha hz), Complex.exp_log ha]
  field_simp

theorem slitPlane_of_nonneg {z : ℂ} (hz : z ≠ 0) (h : 0 ≤ z.re) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  exact h.eq_or_lt.elim (fun he => Or.inr (fun hi => hz (Complex.ext he.symm hi))) Or.inl

variable {a : ℂ} {s t : ℝ} {p : ℝ → ℂ}

theorem offset_stable (ha : a ≠ 0) (hp : Continuous p) (hst : s ≤ t)
    (h : ∀ u ∈ Icc s t, 0 ≤ (a * Complex.exp (p u)).re) : offset a (p t) = offset a (p s) := by
  let _ := Subtype.connectedSpace (isConnected_Icc hst)
  have hj : Continuous (fun u : Icc s t => p u) := hp.comp continuous_subtypeVal
  have hq : Continuous (fun u : Icc s t => branch a (Complex.exp (p u))) :=
    (((continuous_const (y := a)).mul hj.cexp).clog (fun u =>
      slitPlane_of_nonneg (mul_ne_zero ha (Complex.exp_ne_zero _)) (h u u.2))).sub
        continuous_const
  obtain ⟨k,hk⟩ := log_difference hj hq (fun u => (exp_branch ha (Complex.exp_ne_zero _)).symm)
  have he (u : Icc s t) : offset a (p u) = logTurn k :=
    sub_eq_iff_eq_add'.mpr (hk u)
  exact (he ⟨t, hst, le_rfl⟩).trans (he ⟨s, le_rfl, hst⟩).symm

theorem upper_stable (hp : Continuous p) (hst : s ≤ t)
    (h : ∀ u ∈ Icc s t, 0 ≤ (Complex.exp (p u)).im) :
    offset (-I) (p t) = offset (-I) (p s) := by
  apply offset_stable (neg_ne_zero.mpr Complex.I_ne_zero) hp hst
  intro u hu
  simpa using h u hu

theorem lower_stable (hp : Continuous p) (hst : s ≤ t)
    (h : ∀ u ∈ Icc s t, (Complex.exp (p u)).im ≤ 0) :
    offset I (p t) = offset I (p s) := by
  apply offset_stable Complex.I_ne_zero hp hst
  intro u hu
  simpa using h u hu

theorem branch_difference {z : ℂ} (hz : z ≠ 0) (hi : z.im = 0) :
    branch (-I) z - branch I z = logTurn (if z.re < 0 then 1 else 0) := by
  have hr : z.re ≠ 0 := fun he => hz (Complex.ext he hi)
  have hn := neg_ne_zero.mpr Complex.I_ne_zero
  rcases lt_or_gt_of_ne hr with h | h
  · have he : z = -↑(-z.re) := by apply Complex.ext <;> simp [hi]
    rw [ite_eq_left h, branch, branch]
    conv_lhs => rw [he, mul_neg, mul_neg, ← neg_mul, ← neg_mul, neg_neg,
      Complex.log_mul_ofReal _ (neg_pos.mpr h) _ Complex.I_ne_zero,
      Complex.log_mul_ofReal _ (neg_pos.mpr h) _ hn, Complex.log_I, Complex.log_neg_I]
    simp only [logTurn, Int.cast_one]
    ring
  · have he : z = ↑z.re := by apply Complex.ext <;> simp [hi]
    rw [ite_eq_right (not_lt.mpr h.le), branch, branch]
    conv_lhs => rw [he, Complex.log_mul_ofReal _ h _ hn,
      Complex.log_mul_ofReal _ h _ Complex.I_ne_zero]
    simp [logTurn]

theorem offset_jump {p : ℂ} (hi : (Complex.exp p).im = 0) :
    offset I p - offset (-I) p = logTurn (if (Complex.exp p).re < 0 then 1 else 0) := by
  rw [offset, offset, sub_sub_sub_cancel_left, branch_difference (Complex.exp_ne_zero _) hi]

theorem hasWinding_mul {z w : ℝ → ℂ} {k j : ℤ} (hz : HasWinding z k) (hw : HasWinding w j) :
    HasWinding (fun t => z t * w t) (k + j) := by
  obtain ⟨p,hp,he,hk⟩ := hz
  obtain ⟨q,hq,hf,hj⟩ := hw
  refine ⟨fun t => p t + q t,hp.add hq,fun t => ?_,fun t => ?_⟩
  · rw [Complex.exp_add, he, hf]
  · simp only [hk,hj,logTurn, Int.cast_add]
    ring

end LeanK6.Divisibility.FramingMotion
