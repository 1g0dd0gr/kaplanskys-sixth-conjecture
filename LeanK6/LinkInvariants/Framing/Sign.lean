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

public import LeanK6.LinkInvariants.Framing.Regular
public import LeanK6.LinkInvariants.SmoothApproximation.Orientation
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Alternating.Curry

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Framing

open LeanK6.Divisibility.LinkApprox Function Set Module
open scoped Matrix RealInnerProductSpace

theorem blackboard_cross (d : E3) :
    (blackboard d).ofLp = ![(0 : ℝ), 0, 1] ⨯₃ d.ofLp := by
  funext i
  fin_cases i <;> simp [blackboard, cross_apply]

theorem crossBoard_cross (d : E3) :
    (crossBoard d).ofLp = d.ofLp ⨯₃ (blackboard d).ofLp := by
  funext i
  fin_cases i <;> simp [crossBoard, blackboard, xySq, cross_apply, sq]

theorem norm_quarterTurn {d : E3} (hd : Nonvertical d) :
    ‖quarterTurn d‖ = ‖blackboard d‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (quarterTurn d)), ← Real.sqrt_sq (norm_nonneg (blackboard d))]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    quarter_inner_quarter hd, board_inner_board]

theorem norm_twistedBoard {D : ℝ → E3} (hD : RegularDirection D) (k : ℤ) (t : ℝ) :
    ‖twistedBoard D k t‖ = ‖blackboard (D t)‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (twistedBoard D k t)),
    ← Real.sqrt_sq (norm_nonneg (blackboard (D t)))]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, board_inner_board,
    twistedBoard_eq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    board_inner_board, quarter_inner_quarter (hD.nonvertical t), quarter_inner_board,
    board_inner_quarter, mul_zero, add_zero, zero_add]
  congr 1
  rw [← mul_assoc (Real.cos _), ← mul_assoc (Real.sin _), ← add_mul, ← sq, ← sq, Real.cos_sq_add_sin_sq, one_mul]

theorem board_det (d : E3) :
    Stereo.basis3.det ![d, blackboard d, quarterTurn d] = ‖d‖⁻¹ * (‖d‖ ^ 2 * xySq d) := by
  have he (v : E3) (i : Fin 3) : Stereo.basis3.repr v i = v i := by
    simp [Stereo.basis3]
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp only [Basis.toMatrix_apply, he]
  conv_rhs => rw [norm_sq_E3]
  simp [quarterTurn, crossBoard, blackboard, xySq]
  ring

theorem Nonvertical.positive {d : E3} (hd : Nonvertical d) :
    0 < Stereo.basis3.det ![d, blackboard d, quarterTurn d] := by
  rw [board_det]
  have hn := norm_pos_iff.mpr hd.ne_zero
  exact mul_pos (inv_pos.mpr hn) (mul_pos (sq_pos_of_pos hn) hd)

def outward (S : Stereo) (z : E3) (p : Fin 3 → E3) : Fin 4 → E4 :=
  Fin.cons (α := fun _ => E4) (S.back z) (fun i => S.pull z (p i))

theorem outward_det (S : Stereo) (z : E3) (p : Fin 3 → E3) :
    Stereo.basis4.det (outward S z p) = S.jacobian z * Stereo.basis3.det p := by
  let a := (Stereo.basis4.det.curryLeft (S.back z)).compLinearMap (S.pull z).toLinearMap
  have he := AlternatingMap.eq_smul_basis_det Stereo.basis3 a
  exact DFunLike.congr_fun he p

theorem positive_outward {S : Stereo} (hS : S.Positive) (z : E3) {d : E3} (hd : Nonvertical d) :
    0 < Stereo.basis4.det (outward S z ![d, blackboard d, quarterTurn d]) := by
  rw [outward_det]
  exact mul_pos (hS z) hd.positive

end LeanK6.Divisibility.Framing
