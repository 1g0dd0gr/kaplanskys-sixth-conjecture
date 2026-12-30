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

public import LeanK6.LinkInvariants.Annulus.Tips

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

theorem clockwise (hs : s ∈ core) (ht : t ∈ core) (h : s < t)
    (p : wave b ε i s 1 = wave b ε j t 1) (q : 0 < wave b ε i s 1) :
    wave b ε j t 0 < wave b ε i s 0 := by
  have d : 0 < Real.sin (2*π*t - 2*π*s) := by
    refine Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (mul_lt_mul_of_pos_left h (by positivity))) ?_
    nlinarith [Real.pi_pos,hs.1,ht.2]
  have u := mul_pos (mul_pos (rad_pos b ε i s) (rad_pos b ε j t)) d
  apply lt_of_mul_lt_mul_left _ q.le
  conv_rhs => lhs; rw [p]
  rw [wave_y,wave_y,wave_x,wave_x]
  rw [Real.sin_sub] at u
  linarith only [u]

theorem clockwise_iff (hs : s ∈ core) (ht : t ∈ core)
    (p : wave b ε i s 1 = wave b ε j t 1) (q : 0 < wave b ε i s 1) :
    wave b ε j t 0 < wave b ε i s 0 ↔ s < t := by
  refine ⟨fun w => ?_,fun h => clockwise hs ht h p q⟩
  rcases lt_trichotomy s t with h|rfl|h
  · exact h
  · rw [wave_y,wave_y] at p
    rw [wave_y] at q
    have e := mul_right_cancel₀ (right_ne_zero_of_mul q.ne') p
    rw [wave_x,wave_x,e] at w
    exact (lt_irrefl _ w).elim
  exact (lt_asymm (clockwise ht hs h p.symm (q.trans_eq p)) w).elim

theorem right_order (h : Thin b ε es) (he : e ∈ es) (ht : t ∈ core)
    (y : arc b ε (rise i) t 1 = level b ε e) :
    arc b ε (rise i) t 0 < arc b ε (rise e.left) (moment e) 0 ↔
      horizontal (b e.time) i < e.center := by
  have c := h.transcript.checked _ he
  have hs := moment_core e
  have p := level_pos c ε
  rw [arc_rise,arc_rise,clockwise_iff hs ht (show _ = wave (quick b) ε i t 1 from y.symm) p]
  rw [← (arc_mono h (rise i)).lt_iff_lt (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)]
  dsimp only
  rw [y,level,arc_rise,wave_y,wave_y]
  have u : 0 < Real.sin (2*π*moment e) := by
    rw [level,wave_y] at p
    exact pos_of_mul_pos_right p (rad_pos ..).le
  rw [mul_lt_mul_iff_left₀ u,rad,rad,quick_event,quick_event,Real.exp_lt_exp,mul_lt_mul_iff_right₀ h.pos]
  change horizontal (b e.time) i < horizontal (b e.time) e.left ↔ _
  rw [c.tie.1]

def outside (i : Fin m) : Leg m → Prop
  | rise _ => False
  | fall j => i < j

def before (b : Travel g) (e : Event m) : Leg m → Prop
  | rise i => horizontal (b e.time) i < e.center
  | fall _ => True

theorem before_iff (h : Thin b ε es) (he : e ∈ es) (ht : t ∈ core)
    (y : arc b ε A t 1 = level b ε e) :
    before b e A ↔ arc b ε A t 0 < arc b ε (rise e.left) (moment e) 0 := by
  cases A with
  | rise i => exact (right_order h he ht y).symm
  | fall i => exact iff_of_true trivial ((left_neg _ _ _ ht).trans (right_pos _ _ _ (moment_core e)))

theorem before_left (h : Crossing b e) : ¬before b e (rise e.left) := h.tie.1.not_lt

theorem before_right (h : Crossing b e) : ¬before b e (rise e.right) := h.tie.2.not_lt

end LeanK6.Divisibility.Annulus
end

