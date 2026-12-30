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

public import LeanK6.LinkInvariants.Framing.Classification
public import LeanK6.LinkInvariants.Framing.Rounding

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Framing

open LeanK6.Divisibility.LinkApprox Function Set

def detXY (d e : E3) : ℝ := d 0 * e 1 - d 1 * e 0

variable {n : ℕ} [NeZero n]

def ProjectedRegular (v : Fin n → E3) : Prop :=
  ∀ k, detXY (edgeVector v k) (edgeVector v (k + 1)) ≠ 0

theorem detXY_smul (d e : E3) (a b : ℝ) :
    detXY (a • d) (b • e) = a * b * detXY d e := by
  simp [detXY]
  ring

theorem detXY_ne_nonvertical {d e : E3} (h : detXY d e ≠ 0) : Nonvertical d := by
  rw [nonvertical_iff]
  by_contra! hc
  exact h (by simp [detXY, hc.1, hc.2])

theorem blend_nonvertical {d e : E3} (h : detXY d e ≠ 0) (u : ℝ) :
    Nonvertical (blend d e u) := by
  by_cases hu : u = 1
  · rw [hu, blend_one]
    apply detXY_ne_nonvertical (e := d)
    rw [show detXY e d = -detXY d e by unfold detXY; ring]
    exact neg_ne_zero.mpr h
  · apply detXY_ne_nonvertical (e := e)
    have he : detXY (blend d e u) e = (1 - u) * detXY d e := by
      simp [blend, detXY]
      ring
    rw [he]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hu)) h

variable {v : Fin n → E3}

theorem ProjectedRegular.edge (h : ProjectedRegular v) (k : Fin n) :
    Nonvertical (edgeVector v k) := detXY_ne_nonvertical (h k)

theorem ProjectedRegular.corner (h : ProjectedRegular v) (k : Fin n) :
    detXY (velocity v (k - 1)) (velocity v k) ≠ 0 := by
  have hk := h (k - 1)
  rw [sub_add_cancel] at hk
  unfold velocity
  rw [detXY_smul]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  exact mul_ne_zero (mul_ne_zero hn hn) hk

theorem ProjectedRegular.direction (h : ProjectedRegular v) :
    RegularDirection (roundedDirection v) := by
  refine ⟨continuous_roundedDirection _, periodic_roundedDirection _, fun t => ?_⟩
  rw [roundedDirection_cell, index_pred]
  exact blend_nonvertical (h.corner _) _

end LeanK6.Divisibility.Framing
