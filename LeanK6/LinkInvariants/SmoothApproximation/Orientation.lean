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

public import LeanK6.LinkInvariants.SmoothApproximation.Projection

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.LinkApprox
open Set Function Filter Topology Module
open scoped RealInnerProductSpace ContDiff

namespace Stereo

variable (S : Stereo)

theorem push_pull (z w : E3) : S.push (S.back z) (S.pull z w) = w := by
  have hd := (S.hasFDerivAt_forward (S.unit_back z) (S.back_ne_pole z)).comp z
    (S.hasFDerivAt_back z)
  have he : S.forward ∘ S.back = id := funext S.forward_back
  rw [he] at hd
  have h := hd.unique (hasFDerivAt_id z)
  exact DFunLike.congr_fun h w

theorem injective_pull (z : E3) : Injective (S.pull z) :=
  LeftInverse.injective (S.push_pull z)

theorem pull_tangent (z w : E3) : ⟪S.back z, S.pull z w⟫ = 0 := by
  have hd : HasDerivAt (fun a : ℝ => z + a • w) w 0 := by
    simpa only [zero_add, one_smul] using
      (hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const w)
  have hc := ((S.hasFDerivAt_back (z + (0 : ℝ) • w)).comp_hasDerivAt 0 hd).norm_sq
  simp only [comp_apply, S.unit_back, one_pow, zero_smul, add_zero] at hc
  exact (mul_eq_zero.mp (hc.unique (hasDerivAt_const _ _))).resolve_left (by norm_num)

theorem flip_back (z : E3) : S.flip.back z = S.back (-z) := rfl

theorem flip_pull (z w : E3) : S.flip.pull z w = -S.pull (-z) w := by
  have hd := (S.hasFDerivAt_back (-z)).comp z (hasFDerivAt_id (𝕜 := ℝ) z).neg
  have h := (S.flip.hasFDerivAt_back z).unique hd
  rw [h, ContinuousLinearMap.comp_apply]
  exact map_neg (S.pull (-z)) w

def basis3 : Basis (Fin 3) ℝ E3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

def basis4 : Basis (Fin 4) ℝ E4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

def outwardFrame (z : E3) : Fin 4 → E4 :=
  Fin.cons (α := fun _ => E4) (S.back z) (fun i => S.pull z (basis3 i))

def jacobian (z : E3) : ℝ := basis4.det (S.outwardFrame z)

def Positive : Prop := ∀ z, 0 < S.jacobian z

theorem independent_outwardFrame (z : E3) : LinearIndependent ℝ (S.outwardFrame z) := by
  rw [Fintype.linearIndependent_iff]
  intro v hv
  rw [Fin.sum_univ_succ] at hv
  simp only [outwardFrame, Fin.cons_zero, Fin.cons_succ] at hv
  have hv₀ : v 0 = 0 := by
    have he := congrArg (innerSL ℝ (S.back z)) hv
    simpa only [map_add, map_smul, map_sum, map_zero, innerSL_apply_apply, S.pull_tangent,
      smul_zero, Finset.sum_const_zero, real_inner_self_eq_norm_sq, S.unit_back, one_pow,
      smul_eq_mul, mul_one, mul_zero, add_zero] using he
  rw [hv₀, zero_smul, zero_add] at hv
  have hj : ∑ i : Fin 3, v i.succ • basis3 i = 0 := by
    apply S.injective_pull z
    rw [map_sum, map_zero]
    simpa only [map_smul] using hv
  exact Fin.cases hv₀ (Fintype.linearIndependent_iff.mp basis3.linearIndependent
    (fun i => v i.succ) hj)

theorem jacobian_ne_zero (z : E3) : S.jacobian z ≠ 0 := by
  have h := S.independent_outwardFrame z
  exact (basis4.is_basis_iff_det.mp ⟨h, h.span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])⟩).ne_zero

theorem continuous_outwardFrame (j : Fin 4) : Continuous (fun z => S.outwardFrame z j) := by
  have h : Continuous S.pull :=
    ((S.smooth_back (m := 1 + 1)).fderiv_right (m := 1) le_rfl).continuous
  cases j using Fin.cases with
  | zero => exact (S.smooth_back (m := 1)).continuous
  | succ j =>
    simp only [outwardFrame, Fin.cons_succ]
    exact h.clm_apply continuous_const

theorem continuous_jacobian : Continuous S.jacobian := by
  have h : Continuous (fun z => basis4.toMatrix (S.outwardFrame z)) := by
    apply continuous_matrix
    intro i j
    exact (basis4.coord i).continuous_of_finiteDimensional.comp (S.continuous_outwardFrame j)
  exact h.matrix_det

theorem jacobian_flip (z : E3) : S.flip.jacobian z = -S.jacobian (-z) := by
  let c : Fin 4 → ℝ := Fin.cons (α := fun _ => ℝ) 1 (fun _ => -1)
  have h : S.flip.outwardFrame z = fun j => c j • S.outwardFrame (-z) j := by
    funext j
    cases j using Fin.cases with
    | zero => simp only [c, outwardFrame, Fin.cons_zero, one_smul, flip_back]
    | succ j => simp only [c, outwardFrame, Fin.cons_succ, neg_one_smul, flip_pull]
  have hp : ∏ j, c j = -1 := by
    rw [Fin.prod_univ_succ]
    norm_num [c]
  rw [jacobian, jacobian, h, AlternatingMap.map_smul_univ, hp, neg_one_smul]

theorem positive_of_origin (h : 0 < S.jacobian 0) : S.Positive := by
  intro z
  by_contra! he
  obtain ⟨w, hw⟩ := intermediate_value_univ z 0 S.continuous_jacobian
    (show (0 : ℝ) ∈ Icc (S.jacobian z) (S.jacobian 0) from ⟨he, h.le⟩)
  exact S.jacobian_ne_zero w hw

theorem positive_or_flip : S.Positive ∨ S.flip.Positive := by
  rcases (S.jacobian_ne_zero 0).lt_or_gt with hn | hp
  · right
    apply S.flip.positive_of_origin
    rw [S.jacobian_flip, neg_zero]
    exact neg_pos.mpr hn
  · exact Or.inl (S.positive_of_origin hp)

end Stereo

theorem SphereLink.exists_positive_chart {C : Type*} [Countable C] (L : SphereLink C) :
    ∃ S : Stereo, S.Positive ∧ L.Avoids S := by
  obtain ⟨S, h⟩ := L.exists_chart
  rcases S.positive_or_flip with hS | hS
  · exact ⟨S, hS, h⟩
  · exact ⟨S.flip, hS, h.flip⟩

end LeanK6.Divisibility.LinkApprox
