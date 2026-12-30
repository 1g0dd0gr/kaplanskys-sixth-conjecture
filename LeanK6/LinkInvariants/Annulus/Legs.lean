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

public import LeanK6.LinkInvariants.Annulus.Thin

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

inductive Leg (m : ℕ)
  | rise (i : Fin m)
  | fall (i : Fin m)
  deriving DecidableEq, Fintype

open Leg
variable {es : List (Event m)} {a' b' : Leg m}

def traceLeg (g : Equiv.Perm (Fin m)) (f : Fin m → ℝ → E3) : Leg m → ℝ → E3
  | rise i => f i
  | fall i => fun s => f (g.symm i) (1/2-s)

def arc (b : Travel g) (ε : ℝ) := traceLeg g (wave (quick b) ε)

@[simp] theorem arc_rise (b : Travel g) (ε : ℝ) (i : Fin m) :
    arc b ε (rise i) = wave (quick b) ε i := rfl

theorem smooth_arc (hb : Smooth b) (ε : ℝ) (a : Leg m) : ContDiff ℝ ∞ (arc b ε a) := by
  cases a with
  | rise i => exact smooth_wave (smooth_quick hb) _ _
  | fall i => exact (smooth_wave (smooth_quick hb) ε (g.symm i)).comp (contDiff_const.sub contDiff_id)

theorem arc_y_fall (b : Travel g) (ε : ℝ) (i : Fin m) (hs : s ∈ band) :
    arc b ε (fall i) s 1 = reach ε i * Real.sin (2*π*s) := by
  change wave (quick b) ε (g.symm i) (1/2-s) 1 = _
  rw [wave_y,rad_after b _ _ (by constructor <;> linarith [hs.1,hs.2]),Equiv.apply_symm_apply,
    show 2*π*(1/2-s) = π - 2*π*s by ring,Real.sin_pi_sub]

theorem arc_x_fall (b : Travel g) (ε : ℝ) (i : Fin m) (hs : s ∈ band) :
    arc b ε (fall i) s 0 = reach ε i * -Real.cos (2*π*s) := by
  change wave (quick b) ε (g.symm i) (1/2-s) 0 = _
  rw [wave_x,rad_after b _ _ (by constructor <;> linarith [hs.1,hs.2]),Equiv.apply_symm_apply,
    show 2*π*(1/2-s) = π - 2*π*s by ring,Real.cos_pi_sub]

theorem right_pos (b : Travel g) (ε : ℝ) (i : Fin m) (hs : s ∈ core) :
    0 < arc b ε (rise i) s 0 := by
  rw [arc_rise,wave_x]
  exact mul_pos (rad_pos ..) (cosine_pos hs)

theorem left_neg (b : Travel g) (ε : ℝ) (i : Fin m) (hs : s ∈ core) :
    arc b ε (fall i) s 0 < 0 := by
  rw [arc_x_fall _ _ _ (Ioo_subset_Icc_self hs)]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_lt_zero.mpr (cosine_pos hs))

theorem arc_mono (h : Thin b ε es) (a : Leg m) :
    StrictMonoOn (fun s => arc b ε a s 1) band := by
  cases a with
  | rise i => exact climb h.smooth i (h.rising i)
  | fall i =>
    intro s hs t ht e
    dsimp only
    rw [arc_y_fall _ _ _ hs, arc_y_fall _ _ _ ht]
    exact mul_lt_mul_of_pos_left (sine_mono hs ht e) (Real.exp_pos _)

def topIndex (g : Equiv.Perm (Fin m)) : Leg m → Fin m
  | rise i => g i
  | fall i => i

def botIndex : Leg m → Fin m
  | rise i => i
  | fall i => i

theorem arc_bot (b : Travel g) (ε : ℝ) (a : Leg m) :
    arc b ε a (-(1/4)) 1 = -reach ε (botIndex a) := by
  cases a with
  | rise i =>
    rw [arc_rise,wave_y,rad_before b ε i (by norm_num),sine_bot,mul_neg_one]
    rfl
  | fall i =>
    rw [arc_y_fall b ε i (by norm_num [band]),sine_bot,mul_neg_one]
    rfl

theorem arc_top (b : Travel g) (ε : ℝ) (a : Leg m) :
    arc b ε a (1/4) 1 = reach ε (topIndex g a) := by
  cases a with
  | rise i =>
    rw [arc_rise,wave_y,rad_after b ε i (by norm_num),sine_top,mul_one]
    rfl
  | fall i =>
    rw [arc_y_fall b ε i (by norm_num [band]),sine_top,mul_one]
    rfl

theorem arc_bot_x (b : Travel g) (ε : ℝ) (a : Leg m) :
    arc b ε a (-(1/4)) 0 = 0 := by
  cases a with
  | rise i => rw [arc_rise,wave_x,cose_bot,mul_zero]
  | fall i => rw [arc_x_fall b ε i (by norm_num [band]),cose_bot,neg_zero,mul_zero]

theorem arc_top_x (b : Travel g) (ε : ℝ) (a : Leg m) :
    arc b ε a (1/4) 0 = 0 := by
  cases a with
  | rise i => rw [arc_rise,wave_x,cose_top,mul_zero]
  | fall i => rw [arc_x_fall b ε i (by norm_num [band]),cose_top,neg_zero,mul_zero]

end LeanK6.Divisibility.Annulus
end

