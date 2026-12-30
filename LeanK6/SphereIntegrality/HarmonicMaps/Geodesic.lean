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

public import LeanK6.SphereIntegrality.HarmonicMaps.Bary

@[expose] public section

set_option autoImplicit false

/-! # Local geodesics

In a Hadamard space a curve which is geodesic on short intervals is geodesic. -/
noncomputable section
namespace HarmonicMaps
open Hadamard

variable {Y : Type*} [MetricSpace Y] [Hadamard Y]

theorem mid_self (x : Y) : mid x x = x := by
  have := mid_left x x
  rw [dist_self, zero_div] at this
  exact (dist_eq_zero.mp (le_antisymm this dist_nonneg)).symm

theorem mid_near (x y p : Y) : dist p (mid x y) ≤ (dist p x+dist p y)/2 := by
  have := mid_dist_mid p x p y
  rwa [mid_self] at this

/-- A curve which is geodesic on short intervals is geodesic. -/
theorem global_line {g : ℝ → Y} {c r : ℝ} (r0 : 0 < r) (h : ∀ s, ∀ t ∈ Set.Icc 0 r, dist (g s) (g (s+t)) = c*t) (s t : ℝ) :
    dist (g s) (g t) = c*|t-s| := by
  wlog st : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]
    exact this t s (le_of_not_ge st)
  obtain ⟨N, hN⟩ := exists_nat_gt ((t-s)/(r/2))
  have L0 : 0 ≤ t-s := sub_nonneg.mpr st
  have N0 : (0 : ℝ) < N := (div_nonneg L0 (by positivity)).trans_lt hN
  let q := (t-s)/N
  have q0 : 0 ≤ q := div_nonneg L0 N0.le
  have q2 : 2*q ≤ r := by
    rw [div_lt_iff₀ (by positivity)] at hN
    have : q ≤ r/2 := (div_le_iff₀ N0).mpr (by linarith)
    linarith
  have m (j : ℕ) : g (s+(j+1)*q) = mid (g (s+j*q)) (g (s+(j+2)*q)) := by
    have h₁ := h (s+j*q) q ⟨q0, by linarith⟩
    have h₂ := h (s+(j+1)*q) q ⟨q0, by linarith⟩
    have h₃ := h (s+j*q) (2*q) ⟨by linarith, q2⟩
    rw [show s+j*q+q = s+(j+1)*q by ring] at h₁
    rw [show s+(j+1)*q+q = s+(j+2)*q by ring] at h₂
    rw [show s+j*q+2*q = s+(j+2)*q by ring] at h₃
    have := cat (g (s+j*q)) (g (s+(j+2)*q)) (g (s+(j+1)*q))
    rw [h₁, dist_comm (g (s+(j+2)*q)), h₂, h₃] at this
    have z : dist (mid (g (s+j*q)) (g (s+(j+2)*q))) (g (s+(j+1)*q))^2 ≤ 0 := this.trans_eq (by ring)
    exact (dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm z (sq_nonneg _)))).symm
  have a (j : ℕ) : dist (g s) (g (s+j*q)) = c*(j*q) ∧ dist (g s) (g (s+(j+1)*q)) = c*((j+1)*q) := by
    induction j with
    | zero =>
      have := h s q ⟨q0, by linarith⟩
      exact ⟨by simp, by simpa using this⟩
    | succ j ih =>
      push_cast
      refine ⟨ih.2, le_antisymm ?_ ?_⟩
      · have t := dist_triangle (g s) (g (s+(j+1)*q)) (g (s+(j+1+1)*q))
        have h₂ := h (s+(j+1)*q) q ⟨q0, by linarith⟩
        rw [show s+(j+1)*q+q = s+(j+1+1)*q by ring] at h₂
        rw [ih.2, h₂] at t
        linarith
      · have := mid_near (g (s+j*q)) (g (s+(j+2)*q)) (g s)
        rw [← m, ih.1, ih.2, show s+(j+2)*q = s+(j+1+1)*q by ring] at this
        linarith
  have := (a N).1
  rwa [show (N : ℝ)*q = t-s from mul_div_cancel₀ _ N0.ne', add_sub_cancel, ← abs_of_nonneg L0] at this

end HarmonicMaps
