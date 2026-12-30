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

public import LeanK6.LinkInvariants.FramingMotion.Drift

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function

local notation "J" => unitInterval

def side (y : ℝ) : ℝ := if 0 < y then 1 else -1

theorem side_ne (y : ℝ) : side y ≠ 0 := by unfold side; split <;> norm_num

theorem side_mul {f : J → ℝ} (hf : Continuous f) (hn : ∀ u, f u ≠ 0) (u : J) :
    0 < side (f 0) * f u := by
  unfold side
  split
  · next h =>
      rw [one_mul]
      by_contra! he
      obtain ⟨t,_,ht⟩ := isPreconnected_univ.intermediate_value
        (mem_univ u) (mem_univ (0 : J)) hf.continuousOn (show 0 ∈ Icc (f u) (f 0) from ⟨he,h.le⟩)
      exact hn _ ht
  · next h =>
      rw [neg_one_mul,neg_pos]
      by_contra! he
      obtain ⟨t,_,ht⟩ := isPreconnected_univ.intermediate_value
        (mem_univ (0 : J)) (mem_univ u) hf.continuousOn
        (show 0 ∈ Icc (f 0) (f u) from ⟨not_lt.mp h,he⟩)
      exact hn _ ht

theorem side_eq_of_nonneg {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (h : 0 ≤ x*y) :
    side x = side y := by
  rcases mul_pos_iff.mp (lt_of_le_of_ne h (Ne.symm (mul_ne_zero hx hy))) with ⟨a,b⟩ | ⟨a,b⟩
  · simp [side,a,b]
  · simp [side,not_lt.mpr a.le,not_lt.mpr b.le]

theorem mul_neg_path {f g : J → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hn : ∀ u, f u ≠ 0) (hm : ∀ u, g u ≠ 0) (h : f 0 * g 0 < 0) (u : J) :
    f u * g u < 0 := by
  have he := side_mul (hf.mul hg) (fun v => mul_ne_zero (hn v) (hm v)) u
  simpa [side,not_lt.mpr h.le] using he

variable {a b : J → E3} {D W : J → ℝ → E3} {p q : ℝ → ℂ} {s : ℝ}
  {A B : J → ℝ} {T : ℝ → ℝ}

theorem continuous_horizontalTime (ha : Continuous a) (hb : Continuous b)
    (hne : ∀ u, a u 1 * b u 1 < 0) : Continuous fun u => horizontalTime (a u) (b u) := by
  unfold horizontalTime
  refine Continuous.div (by fun_prop) (by fun_prop) (fun u => sub_ne_zero.mpr ?_)
  intro h
  have he := hne u
  rw [h] at he
  exact not_lt.mpr (mul_self_nonneg _) he

theorem LoggedMotion.drift_blend (h : LoggedMotion D W p q)
    (ht : Continuous T) (hd : ∀ u t, t ∈ Icc (0 : ℝ) 1 → D u (T t) = blend (a u) (b u) t)
    (hs : s ≠ 0) (hA : Continuous A) (hB : Continuous B)
    (h₀ : ∀ u, A u ∈ Icc (0 : ℝ) 1) (h₁ : ∀ u, B u ∈ Icc (0 : ℝ) 1)
    (hy : ∀ u, 0 ≤ s * blend (a u) (b u) (A u) 1)
    (hz : ∀ u, 0 ≤ s * blend (a u) (b u) (B u) 1) :
    drift D W p q s (fun u => T (B u)) = drift D W p q s (fun u => T (A u)) := by
  let L (u t : J) := (1 - (t : ℝ)) * A u + (t : ℝ) * B u
  have hm (u t : J) : L u t ∈ Icc (0 : ℝ) 1 :=
    convex_Icc (𝕜 := ℝ) _ _ (h₀ u) (h₁ u) (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
  have hc : Continuous (uncurry fun u t => T (L u t)) := by
    unfold uncurry L
    fun_prop
  have hy' (u t : J) : 0 ≤ s * D u (T (L u t)) 1 := by
    rw [hd u _ (hm u t)]
    have hp := add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (hy u)) (mul_nonneg t.2.1 (hz u))
    convert hp using 1
    simp only [blend_apply,L]
    ring
  have he := h.drift_segment hc hs hy'
  simpa [L] using he

def segmentIndex (a b : J → E3) : ℤ :=
  if a 0 1 * b 0 1 < 0 then
    sign (b 0 1) * poleIndex (fun u => horizontal (a u) (b u))
  else 0

theorem LoggedMotion.drift_affine (h : LoggedMotion D W p q)
    (ht : Continuous T) (hd : ∀ u t, t ∈ Icc (0 : ℝ) 1 → D u (T t) = blend (a u) (b u) t)
    (ha : Continuous a) (hb : Continuous b) (hn : ∀ u, a u 1 ≠ 0) (hm : ∀ u, b u 1 ≠ 0) :
    drift D W p q (side (b 0 1)) (fun _ => T 1) -
    drift D W p q (side (a 0 1)) (fun _ => T 0) = logTurn (segmentIndex a b) := by
  have hca : Continuous (fun u => a u 1) := by fun_prop
  have hcb : Continuous (fun u => b u 1) := by fun_prop
  have hy (u : J) : 0 ≤ side (a 0 1) * blend (a u) (b u) 0 1 := by
    rw [blend_zero]
    exact (side_mul hca hn u).le
  have hz (u : J) : 0 ≤ side (b 0 1) * blend (a u) (b u) 1 1 := by
    rw [blend_one]
    exact (side_mul hcb hm u).le
  unfold segmentIndex
  split
  · next he =>
      let R (u : J) := horizontalTime (a u) (b u)
      have hneg := mul_neg_path hca hcb hn hm he
      have hr : Continuous R := continuous_horizontalTime ha hb hneg
      have hR (u : J) := horizontalTime_mem (hneg u)
      have hzero (u : J) : blend (a u) (b u) (R u) 1 = 0 :=
        horizontal_y (hn u) (hm u) (hneg u)
      have h₀ := h.drift_blend ht hd (side_ne (a 0 1)) (A := fun _ => 0)
        continuous_const hr (by simp) hR hy (by intro u; rw [hzero,mul_zero])
      have h₁ := h.drift_blend ht hd (side_ne (b 0 1)) hr (B := fun _ => 1)
        continuous_const hR (by simp) (by intro u; rw [hzero,mul_zero]) hz
      rw [h₁,← h₀]
      have hj := h.drift_jump (T := fun u => T (R u)) (ht.comp hr)
        (fun u => by rw [hd u _ (hR u)]; exact hzero u)
      have hd' (u : J) : D u (T (R u)) = horizontal (a u) (b u) := hd u _ (hR u)
      simp only [hd'] at hj
      rcases mul_neg_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · simp only [side,sign,h₁,not_lt.mpr h₂.le,↓reduceIte,neg_one_mul]
        rw [← neg_sub,hj]
        simp [logTurn]
      · simp only [side,sign,h₂,not_lt.mpr h₁.le,↓reduceIte,one_mul]
        exact hj
  · next he =>
      have heq := side_eq_of_nonneg (hn 0) (hm 0) (not_lt.mp he)
      rw [heq] at hy ⊢
      rw [show logTurn 0 = 0 by simp [logTurn],sub_eq_zero]
      exact h.drift_blend ht hd (side_ne _) (A := fun _ => 0) (B := fun _ => 1)
        continuous_const continuous_const (by simp) (by simp) hy hz

end LeanK6.Divisibility.FramingMotion
