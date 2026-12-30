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

public import LeanK6.LinkInvariants.SmoothApproximation.Pole
public import LeanK6.LinkInvariants.Framing.Winding

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanK6.Divisibility.Framing

open LeanK6.Divisibility.LinkApprox Function Set
open scoped RealInnerProductSpace

def xySq (d : E3) : ℝ := d 0 ^ 2 + d 1 ^ 2

def Nonvertical (d : E3) : Prop := 0 < xySq d

def blackboard (d : E3) : E3 := WithLp.toLp 2 ![-d 1, d 0, 0]

def crossBoard (d : E3) : E3 := WithLp.toLp 2 ![-d 2 * d 0, -d 2 * d 1, xySq d]

def quarterTurn (d : E3) : E3 := ‖d‖⁻¹ • crossBoard d

def tangential (d v : E3) : ℝ := ⟪d, v⟫ / ‖d‖ ^ 2

def normalCoord (d v : E3) : ℂ :=
  ↑(⟪blackboard d, v⟫ / xySq d) + ↑(⟪quarterTurn d, v⟫ / xySq d) * Complex.I

def reassemble (d : E3) (a : ℝ) (z : ℂ) : E3 :=
  a • d + z.re • blackboard d + z.im • quarterTurn d

variable {d v : E3}

theorem nonvertical_iff : Nonvertical d ↔ d 0 ≠ 0 ∨ d 1 ≠ 0 := by
  unfold Nonvertical xySq
  constructor
  · contrapose!
    rintro ⟨h, h'⟩
    simp [h, h']
  · rintro (h | h) <;> positivity

theorem Nonvertical.ne_zero (hd : Nonvertical d) : d ≠ 0 := by
  rintro rfl
  simp [nonvertical_iff] at hd

theorem Nonvertical.ne (hd : Nonvertical d) : xySq d ≠ 0 := ne_of_gt hd

theorem Nonvertical.norm_ne (hd : Nonvertical d) : ‖d‖ ≠ 0 :=
  norm_ne_zero_iff.mpr hd.ne_zero

theorem inner_E3 (d v : E3) : ⟪d, v⟫ = d 0 * v 0 + d 1 * v 1 + d 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, mul_comm, add_assoc]

theorem norm_sq_E3 (d : E3) : ‖d‖ ^ 2 = xySq d + d 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_E3]
  simp [xySq, sq]

@[simp] theorem board_inner_direction (d : E3) : ⟪blackboard d, d⟫ = 0 := by
  simp [inner_E3, blackboard, mul_comm]

@[simp] theorem cross_inner_direction (d : E3) : ⟪crossBoard d, d⟫ = 0 := by
  simp [inner_E3, crossBoard, xySq]
  ring

@[simp] theorem cross_inner_board (d : E3) : ⟪crossBoard d, blackboard d⟫ = 0 := by
  simp [inner_E3, crossBoard, blackboard]
  ring

@[simp] theorem board_inner_board (d : E3) : ⟪blackboard d, blackboard d⟫ = xySq d := by
  rw [inner_E3]
  simp [blackboard, xySq, sq, add_comm]

theorem cross_inner_cross (d : E3) : ⟪crossBoard d, crossBoard d⟫ = ‖d‖ ^ 2 * xySq d := by
  rw [norm_sq_E3, inner_E3]
  simp [crossBoard, xySq]
  ring

@[simp] theorem quarter_inner_direction (d : E3) : ⟪quarterTurn d, d⟫ = 0 := by
  simp [quarterTurn, real_inner_smul_left]

@[simp] theorem quarter_inner_board (d : E3) : ⟪quarterTurn d, blackboard d⟫ = 0 := by
  simp [quarterTurn, real_inner_smul_left]

@[simp] theorem board_inner_quarter (d : E3) : ⟪blackboard d, quarterTurn d⟫ = 0 := by
  rw [real_inner_comm, quarter_inner_board]

theorem quarter_inner_quarter (hd : Nonvertical d) :
    ⟪quarterTurn d, quarterTurn d⟫ = xySq d := by
  rw [quarterTurn, real_inner_smul_left, real_inner_smul_right, cross_inner_cross]
  field_simp [hd.norm_ne]

@[simp] theorem normalCoord_re (d v : E3) :
    (normalCoord d v).re = ⟪blackboard d, v⟫ / xySq d := by
  simp [normalCoord]

@[simp] theorem normalCoord_im (d v : E3) :
    (normalCoord d v).im = ⟪quarterTurn d, v⟫ / xySq d := by
  simp [normalCoord]

theorem normalCoord_reassemble (hd : Nonvertical d) (a : ℝ) (z : ℂ) :
    normalCoord d (reassemble d a z) = z := by
  apply Complex.ext <;> simp only [normalCoord_re, normalCoord_im, reassemble, inner_add_right,
    real_inner_smul_right, board_inner_board, quarter_inner_quarter hd, board_inner_direction,
    quarter_inner_direction, quarter_inner_board, board_inner_quarter] <;> simp [hd.ne]

theorem reassemble_normalCoord (hd : Nonvertical d) (v : E3) :
    reassemble d (tangential d v) (normalCoord d v) = v := by
  have he : (⟪quarterTurn d, v⟫ / xySq d) • quarterTurn d =
      (⟪crossBoard d, v⟫ / (xySq d * ‖d‖ ^ 2)) • crossBoard d := by
    rw [quarterTurn, real_inner_smul_left, smul_smul]
    congr 1
    field_simp [hd.ne, hd.norm_ne]
  rw [reassemble, normalCoord_re, normalCoord_im, he, tangential]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hd.ne, hd.norm_ne]
  rw [norm_sq_E3]
  fin_cases i <;> simp [inner_E3, blackboard, crossBoard, xySq] <;> ring

theorem normalCoord_smul_direction (d : E3) (a : ℝ) : normalCoord d (a • d) = 0 := by
  simp [normalCoord, real_inner_smul_right]

theorem transverse_iff (hd : Nonvertical d) :
    LinearIndependent ℝ ![d, v] ↔ normalCoord d v ≠ 0 := by
  rw [linearIndependent_fin2]
  change (v ≠ 0 ∧ ∀ a : ℝ, a • v ≠ d) ↔ _
  constructor
  · rintro ⟨h₀, h⟩ he
    have hv := reassemble_normalCoord hd v
    simp only [he, reassemble, Complex.zero_re, Complex.zero_im, zero_smul, add_zero] at hv
    have ht : tangential d v ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at hv
      exact h₀ hv.symm
    exact h (tangential d v)⁻¹ ((congrArg ((tangential d v)⁻¹ • ·) hv.symm).trans
      (inv_smul_smul₀ ht d))
  · intro h
    refine ⟨fun hv => h (by simp [hv, normalCoord]), fun a ha => ?_⟩
    have ha₀ : a ≠ 0 := by
      intro he
      rw [he, zero_smul] at ha
      exact hd.ne_zero ha.symm
    have hv : v = a⁻¹ • d := by rw [← ha, inv_smul_smul₀ ha₀]
    exact h (by rw [hv, normalCoord_smul_direction])

theorem continuous_xySq : Continuous xySq := by
  unfold xySq
  fun_prop

theorem continuous_blackboard : Continuous blackboard := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  exact continuous_pi (fun i => by fin_cases i <;> simp <;> fun_prop)

theorem continuous_crossBoard : Continuous crossBoard := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  exact continuous_pi (fun i => by fin_cases i <;> simp [xySq] <;> fun_prop)

variable {X : Type*} [TopologicalSpace X] {D V : X → E3}

theorem continuous_quarterTurn (hD : Continuous D) (hn : ∀ x, Nonvertical (D x)) :
    Continuous (fun x => quarterTurn (D x)) :=
  (hD.norm.inv₀ (fun x => (hn x).norm_ne)).smul (continuous_crossBoard.comp hD)

theorem continuous_tangential (hD : Continuous D) (hn : ∀ x, Nonvertical (D x))
    (hV : Continuous V) : Continuous (fun x => tangential (D x) (V x)) :=
  (hD.inner hV).div (hD.norm.pow 2) (fun x => pow_ne_zero _ (hn x).norm_ne)

theorem continuous_normalCoord (hD : Continuous D) (hn : ∀ x, Nonvertical (D x))
    (hV : Continuous V) : Continuous (fun x => normalCoord (D x) (V x)) := by
  have hq := continuous_xySq.comp hD
  have h₀ (x : X) : (xySq ∘ D) x ≠ 0 := (hn x).ne
  exact (Complex.continuous_ofReal.comp
    (((continuous_blackboard.comp hD).inner hV).div hq h₀)).add
      ((Complex.continuous_ofReal.comp
        (((continuous_quarterTurn hD hn).inner hV).div hq h₀)).mul continuous_const)

theorem continuous_reassemble {a : X → ℝ} {z : X → ℂ}
    (hD : Continuous D) (hn : ∀ x, Nonvertical (D x))
    (ha : Continuous a) (hz : Continuous z) :
    Continuous (fun x => reassemble (D x) (a x) (z x)) :=
  ((ha.smul hD).add (hz.re.smul (continuous_blackboard.comp hD))).add
    (hz.im.smul (continuous_quarterTurn hD hn))

end LeanK6.Divisibility.Framing
