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

public import LeanK6.LinkInvariants.FramingMotion.Corner

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function

variable {n : ℕ} [NeZero n]

def NoFlat (v : Fin n → E3) : Prop := ∀ k, v (k + 1) 1 ≠ v k 1

def turn (v : Fin n → E3) (k : Fin n) : ℤ := cornerCount (velocity v (k-1)) (velocity v k)

def horizontalAt (v : Fin n → E3) (k : Fin n) : E3 :=
  horizontal (velocity v (k-1)) (velocity v k)

def cutLoop (c : ℝ → ℝ) (D : ℝ → E3) (t : ℝ) : ℂ := cut c (D t)

def residueAlong (D : ℝ → E3) (p : ℝ → ℂ) (t : ℝ) : ℂ := residue (D t 1) (p t)

variable {c : ℝ → ℝ} {v : Fin n → E3} {p : ℝ → ℂ}

theorem NoFlat.ne (h : NoFlat v) (k : Fin n) : velocity v k 1 ≠ 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp [velocity,edgeVector, hn, sub_ne_zero.mpr (h k)]

theorem residue_segment {a b : E3} {D : ℝ → E3} {U : ℝ → ℝ}
    (ha : a 1 ≠ 0) (hb : b 1 ≠ 0)
    (hg : ∀ t, Admissible c (D t)) (hp : Continuous p)
    (he : ∀ t, Complex.exp (p t) = cutLoop c D t)
    (hU : Continuous U) (hD : ∀ u ∈ Icc (0 : ℝ) 1, D (U u) = blend a b u) :
    residueAlong D p (U 1) - residueAlong D p (U 0) = logTurn (cornerCount a b) := by
  rw [residueAlong,residueAlong,hD _ (by simp),hD _ (by simp),blend_zero,blend_one]
  apply corner_residue (c := c) (p := p ∘ U) ha hb _ (hp.comp hU)
  · intro u hu
    rw [comp_apply,he,cutLoop,hD u hu]
  · intro u hu
    rw [← hD u hu]
    exact hg _

theorem residue_cell (hv : NoFlat v) (hg : ∀ t, Admissible c (roundedDirection v t))
    (hp : Continuous p) (he : ∀ t, Complex.exp (p t) = cutLoop c (roundedDirection v) t)
    (k : Fin n) :
    residueAlong (roundedDirection v) p ((k.val + 1 : ℝ) / n) -
    residueAlong (roundedDirection v) p (k.val / (n : ℝ)) = logTurn (turn v k) := by
  have h₁ := residue_segment (U := fun u => (k.val + u / 2) / n)
    (hv.ne (k - 1)) (hv.ne k) hg hp he (by fun_prop)
    (fun _ hu => (rounded_corner v v k hu).1)
  have h₂ := residue_segment (U := fun u => (k.val + (1 + u) / 2) / n)
    (hv.ne k) (hv.ne k) hg hp he (by fun_prop)
    (fun _ hu => by rw [blend_self]; exact (rounded_edge v v k hu).1)
  have hz : cornerCount (velocity v k) (velocity v k) = 0 :=
    ite_eq_right (not_lt.mpr (mul_self_nonneg _))
  rw [hz, show logTurn 0 = 0 by simp [logTurn],sub_eq_zero] at h₂
  norm_num at h₁ h₂
  rw [h₂, h₁, turn]

theorem residue_period {D : ℝ → E3} {k : ℤ} (hD : Periodic D 1)
    (he : ∀ t, Complex.exp (p t) = cutLoop c D t) (hk : ∀ t, p (t+1) = p t + logTurn k) :
    residueAlong D p 1 - residueAlong D p 0 = logTurn k := by
  have hd : D 1 = D 0 := by simpa using hD 0
  have hl : p 1 = p 0 + logTurn k := by simpa using hk 0
  unfold residueAlong residue offset
  simp only [he,cutLoop,hd]
  rw [hl]
  abel

theorem hasWinding_cutLoop (hr : ProjectedRegular v) (hv : NoFlat v) (hc : Continuous c)
    (hg : ∀ t, Admissible c (roundedDirection v t)) :
    HasWinding (cutLoop c (roundedDirection v)) (∑ k, turn v k) := by
  have hD := hr.direction
  obtain ⟨j,p,hp,he,hj⟩ := exists_winding (z := cutLoop c (roundedDirection v))
    ((continuous_cut hc).comp hD.continuous) (fun t => congrArg (cut c) (hD.periodic t))
    (fun t => cut_ne_zero (hD.nonvertical t) (hg t))
  let f (m : ℕ) := residueAlong (roundedDirection v) p (m / (n : ℝ))
  have hstep (k : Fin n) : f (k.val+1) - f k.val = logTurn (turn v k) := by
    simp only [f,Nat.cast_add,Nat.cast_one]
    exact residue_cell hv hg hp he k
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hsum : logTurn (∑ k, turn v k) = logTurn j := by
    calc
      _ = ∑ k, logTurn (turn v k) := by simp [logTurn, Finset.sum_mul]
      _ = ∑ k : Fin n, (f (k.val+1) - f k.val) :=
        Finset.sum_congr rfl (fun k _ => (hstep k).symm)
      _ = f n - f 0 := (Fin.sum_univ_eq_sum_range (fun i => f (i+1) - f i) n).trans
        (Finset.sum_range_sub f n)
      _ = _ := by
        simp only [f, div_self hn, Nat.cast_zero,zero_div]
        exact residue_period hD.periodic he hj
  rw [logTurn_injective hsum]
  exact ⟨p,hp,he,hj⟩

end LeanK6.Divisibility.FramingMotion
