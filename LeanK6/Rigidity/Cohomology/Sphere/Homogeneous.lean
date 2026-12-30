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

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! A common affine chart for finitely many homogeneous coordinates in §4.6. -/

namespace LeanK6.PeriodMaps.Sphere.Geo.FractionalLinear

variable {I : Type*}

/-- A finite family of nonzero columns admits one row `(1,a)` nonzero on every column. -/
theorem exists_homogeneous_slope [Finite I] (v : I → Fin 2 → ℂ) (hv : ∀ i, v i ≠ 0) :
    ∃ a : ℂ, ∀ i, v i 0 + a * v i 1 ≠ 0 := by
  obtain ⟨a, ha⟩ := (Set.finite_range fun i => -(v i 0) / v i 1).exists_notMem
  refine ⟨a, fun i h => ?_⟩
  by_cases hi : v i 1 = 0
  · have hi₀ : v i 0 = 0 := by simpa [hi] using h
    exact hv i (funext (Fin.forall_fin_two.mpr ⟨hi₀, hi⟩))
  · exact ha ⟨i, (div_eq_iff hi).mpr (eq_neg_of_add_eq_zero_right h).symm⟩

/-- Complete the chosen bottom row to a matrix of determinant one. -/
noncomputable def homogeneousChart (a : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![0, -1; 1, a], by simp [Matrix.det_fin_two_of]⟩

theorem homogeneousChart_row_one (a : ℂ) : homogeneousChart a 1 = ![1, a] := rfl

theorem homogeneousChart_mulVec_one (a : ℂ) (u : Fin 2 → ℂ) :
    ((homogeneousChart a : Matrix (Fin 2) (Fin 2) ℂ).mulVec u) 1 = u 0 + a * u 1 := by
  simp only [Matrix.mulVec, Matrix.vec2_dotProduct]
  change 1 * u 0 + a * u 1 = _
  rw [one_mul]

/-- All marks are finite in one determinant-one chart. -/
theorem exists_sl2_mulVec_one_ne_zero [Finite I] (v : I → Fin 2 → ℂ) (hv : ∀ i, v i ≠ 0) :
    ∃ M : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      ∀ i, ((M : Matrix (Fin 2) (Fin 2) ℂ).mulVec (v i)) 1 ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_homogeneous_slope v hv
  refine ⟨homogeneousChart a, fun i => ?_⟩
  rw [homogeneousChart_mulVec_one]
  exact ha i

/-- The cross determinant of two columns is unchanged by any determinant-one matrix. -/
theorem sl2_mulVec_cross_det (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (u w : Fin 2 → ℂ) :
    M.val.mulVec u 0 * M.val.mulVec w 1 - M.val.mulVec u 1 * M.val.mulVec w 0 =
      u 0 * w 1 - u 1 * w 0 := by
  have h := Matrix.det_mul M.val (Matrix.of ![u, w]).transpose
  rw [M.property, one_mul, Matrix.det_fin_two, Matrix.det_fin_two] at h
  rw [mul_comm (M.val.mulVec u 1), mul_comm (u 1)]
  exact h

/-- The difference of the two affine coordinates, with its original cross determinant. -/
theorem sl2_mulVec_ratio_sub (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (u w : Fin 2 → ℂ)
    (hu : M.val.mulVec u 1 ≠ 0) (hw : M.val.mulVec w 1 ≠ 0) :
    M.val.mulVec u 0 / M.val.mulVec u 1 - M.val.mulVec w 0 / M.val.mulVec w 1 =
      (u 0 * w 1 - u 1 * w 0) / (M.val.mulVec u 1 * M.val.mulVec w 1) := by
  rw [div_sub_div _ _ hu hw, sl2_mulVec_cross_det]

/-- One matrix simultaneously makes every ratio defined and separates all the marks. -/
theorem exists_sl2_mulVec_pairwise_ratio [Finite I] (v : I → Fin 2 → ℂ)
    (hv : ∀ i, v i ≠ 0)
    (hcross : Pairwise (fun i j => v i 0 * v j 1 - v i 1 * v j 0 ≠ 0)) :
    ∃ M : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (∀ i, ((M : Matrix (Fin 2) (Fin 2) ℂ).mulVec (v i)) 1 ≠ 0) ∧
      Pairwise (fun i j =>
        M.val.mulVec (v i) 0 / M.val.mulVec (v i) 1 ≠
          M.val.mulVec (v j) 0 / M.val.mulVec (v j) 1) := by
  obtain ⟨M, hM⟩ := exists_sl2_mulVec_one_ne_zero v hv
  refine ⟨M, hM, fun i j hij => sub_ne_zero.mp ?_⟩
  rw [sl2_mulVec_ratio_sub M (v i) (v j) (hM i) (hM j)]
  exact div_ne_zero (hcross hij) (mul_ne_zero (hM i) (hM j))

end LeanK6.PeriodMaps.Sphere.Geo.FractionalLinear
