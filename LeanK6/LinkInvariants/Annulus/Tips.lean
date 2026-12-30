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

public import LeanK6.LinkInvariants.Annulus.Directions

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Annulus
open SpatialBraid LinkLimit LinkApprox Framing LeanK6.Statements.Links
open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo
open Set Filter Topology Function
open scoped Classical ContDiff Real
variable {m n : ℕ} {g : Equiv.Perm (Fin m)} {b : Travel g} {i j : Fin m}
    {s t u r a d ε : ℝ} {I J C : Type*} {l : Filter I} {D : Type}
open Leg
variable {es : List (Event m)} {e f : Event m} {A B : Leg m}

theorem fall_deriv (hb : Smooth b) (ε : ℝ) (i : Fin m) (s : ℝ) :
    deriv (arc b ε (fall i)) s = -deriv (wave (quick b) ε (g.symm i)) (1/2-s) := by
  have d := (smooth_wave (smooth_quick hb) ε (g.symm i)).differentiable (by simp)
  have x := (d (1/2-s)).hasDerivAt.scomp s ((hasDerivAt_id' s).const_sub (1/2))
  rw [neg_one_smul] at x
  exact x.deriv

theorem tip_bot (hb : Smooth b) (ε : ℝ) (i : Fin m) :
    0 < skew 0 (deriv (arc b ε (rise i)) (-(1/4))) ∧
    skew 0 (deriv (arc b ε (fall i)) (-(1/4))) < 0 := by
  have k : 2*π * (1/2 - -(1/4)) = π - 2*π*(-(1/4)) := by ring
  simp only [skew_apply,zero_mul,add_zero,arc_rise,fall_deriv hb,PiLp.neg_apply,dx (smooth_quick hb),
    k,Real.cos_pi_sub,Real.sin_pi_sub,cose_bot,sine_bot,neg_zero,mul_zero,zero_add,neg_neg,one_mul]
  exact ⟨mul_pos (rad_pos ..) (by positivity),neg_lt_zero.mpr (mul_pos (rad_pos ..) (by positivity))⟩

theorem tip_top (hb : Smooth b) (ε : ℝ) (i : Fin m) :
    skew 0 (deriv (arc b ε (rise i)) (1/4)) < 0 ∧
    0 < skew 0 (deriv (arc b ε (fall (g i))) (1/4)) := by
  simp only [skew_apply,zero_mul,add_zero,arc_rise,fall_deriv hb,PiLp.neg_apply,dx (smooth_quick hb),
    show (1/2-1/4 : ℝ) = 1/4 by norm_num,Equiv.symm_apply_apply,cose_top,sine_top,neg_one_mul,
    mul_zero,zero_add,mul_neg,neg_neg,neg_zero]
  exact ⟨neg_lt_zero.mpr (mul_pos (rad_pos ..) (by positivity)),mul_pos (rad_pos ..) (by positivity)⟩

theorem band_split (hs : s ∈ band) : s = -(1/4) ∨ s = 1/4 ∨ s ∈ core := by
  rcases hs.1.eq_or_lt with x|x
  · exact .inl x.symm
  exact .inr (hs.2.eq_or_lt.imp_right fun y => ⟨x,y⟩)

theorem left_right_tie (h : Thin b ε es) (hs : s ∈ band) (ht : t ∈ band)
    (e : SameXY (arc b ε (rise i) s) (arc b ε (fall j) t)) :
    (s = -(1/4) ∧ t = -(1/4) ∧ i = j) ∨ (s = 1/4 ∧ t = 1/4 ∧ g i = j) := by
  obtain ⟨x,y⟩ := e
  have p (z : s ∈ core) := right_pos b ε i z
  have q (z : t ∈ core) := left_neg b ε j z
  rcases band_split hs with rfl|rfl|hl <;> rcases band_split ht with rfl|rfl|hr
  · rw [arc_bot,arc_bot] at y
    exact .inl ⟨rfl,rfl,(reach_mono h.pos).injective (neg_injective y)⟩
  · rw [arc_bot,arc_top] at y
    linarith [reach_one h.pos (botIndex (rise i)),reach_one h.pos (topIndex g (fall j))]
  · rw [arc_bot_x] at x
    exact ((q hr).ne x.symm).elim
  · rw [arc_top,arc_bot] at y
    linarith [reach_one h.pos (topIndex g (rise i)),reach_one h.pos (botIndex (fall j))]
  · rw [arc_top,arc_top] at y
    exact .inr ⟨rfl,rfl,(reach_mono h.pos).injective y⟩
  · rw [arc_top_x] at x
    exact ((q hr).ne x.symm).elim
  · rw [arc_bot_x] at x
    exact ((p hl).ne x.symm).elim
  · rw [arc_top_x] at x
    exact ((p hl).ne x.symm).elim
  · exact ((p hl).not_ge (x.trans_le (q hr).le)).elim

end LeanK6.Divisibility.Annulus
end

