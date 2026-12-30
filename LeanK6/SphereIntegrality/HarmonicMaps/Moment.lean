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

public import LeanK6.SphereIntegrality.HarmonicMaps.Germ
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The moments of the radial density -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

theorem bell_cont : Continuous fun ζ : W => bell (‖ζ‖^2) := bell_smooth.continuous.comp (by fun_prop)

theorem bell_off {ζ : W} (h : 29 ≤ ‖ζ‖) : bell (‖ζ‖^2) = 0 := bell_zero (by nlinarith)

theorem bell_int {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : W → V} (cu : Continuous u) : Integrable fun ζ : W => bell (‖ζ‖^2) • u ζ :=
  (bell_cont.smul cu).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : W) 29) fun ζ h => by
    rw [mem_closedBall_zero_iff, not_le] at h
    change bell (‖ζ‖^2) • u ζ = 0
    rw [bell_off h.le, zero_smul])

theorem bell_odd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : W → V} (h : ∀ ζ, u (-ζ) = -u ζ) : ∫ ζ : W, bell (‖ζ‖^2) • u ζ = 0 := by
  have e := integral_neg_eq_self (fun ζ : W => bell (‖ζ‖^2) • u ζ) volume
  simp only [norm_neg, h, smul_neg, integral_neg] at e
  have t : (2 : ℝ) • ∫ ζ : W, bell (‖ζ‖^2) • u ζ = 0 := by
    rw [two_smul]; nth_rewrite 1 [← e]; exact neg_add_cancel _
  exact (smul_eq_zero.mp t).resolve_left two_ne_zero

variable (W) in
theorem bell_mass : 0 < ∫ ζ : W, bell (‖ζ‖^2) := by
  refine bell_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero (HasCompactSupport.intro (isCompact_closedBall (0 : W) 29) fun ζ h => by
    rw [mem_closedBall_zero_iff, not_le] at h
    exact bell_off h.le) (fun _ => bell_nonneg _) (x := 0) ?_
  rw [norm_zero, bell_one (by norm_num)]; exact one_ne_zero

variable (W) in
theorem exists_moment : ∃ m : ℝ, 0 < m ∧ ∀ a c : W, ∫ ζ, bell (‖ζ‖^2)*(⟪ζ, a⟫*⟪ζ, c⟫) = m*⟪a, c⟫ := by
  rcases subsingleton_or_nontrivial W with s | nt
  · refine ⟨1, one_pos, fun a c => ?_⟩
    simp [Subsingleton.elim a 0]
  let Q (a c : W) : ℝ := ∫ ζ, bell (‖ζ‖^2)*(⟪ζ, a⟫*⟪ζ, c⟫)
  have i (a c : W) : Integrable fun ζ => bell (‖ζ‖^2)*(⟪ζ, a⟫*⟪ζ, c⟫) := bell_int (u := fun ζ => ⟪ζ, a⟫*⟪ζ, c⟫) (by fun_prop)
  have rot (a c : W) (h : ‖a‖ = ‖c‖) : Q a a = Q c c := by
    let P : W ≃ₗᵢ[ℝ] W := Submodule.reflection (ℝ ∙ (a - c))ᗮ
    have e : P a = c := Submodule.reflection_sub h
    have := P.measurePreserving.integral_comp' (f := P.toMeasurableEquiv) (fun ζ : W => bell (‖ζ‖^2)*(⟪ζ, c⟫*⟪ζ, c⟫))
    simp only [Q]
    rw [← this]
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    change _ = bell (‖P ζ‖^2)*(⟪P ζ, c⟫*⟪P ζ, c⟫)
    rw [P.norm_map, ← e, P.inner_map_map]
  obtain ⟨e, he⟩ := exists_norm_eq W zero_le_one
  have Q2 (t : ℝ) (a : W) : Q (t • a) (t • a) = t^2*Q a a := by
    simp only [Q]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    simp only [inner_smul_right]; ring
  have sq (a : W) : Q a a = Q e e*⟪a, a⟫ := by
    have := rot a (‖a‖ • e) (by rw [norm_smul, norm_norm, he, mul_one])
    rw [this, Q2, real_inner_self_eq_norm_sq, mul_comm]
  refine ⟨Q e e, ?_, fun a c => ?_⟩
  · refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (bell_cont.mul (by fun_prop)) (HasCompactSupport.intro (isCompact_closedBall (0 : W) 29)
      fun ζ h => ?_) (fun ζ => mul_nonneg (bell_nonneg _) (mul_self_nonneg _)) (x := e) ?_
    · rw [mem_closedBall_zero_iff, not_le] at h
      rw [bell_off h.le, zero_mul]
    · rw [real_inner_self_eq_norm_sq, he, bell_one (by norm_num)]; norm_num
  · have h₁ := sq (a+c)
    have h₂ := sq (a-c)
    have p : Q (a+c) (a+c)-Q (a-c) (a-c) = 4*Q a c := by
      simp only [Q]
      rw [← integral_sub (i _ _) (i _ _), ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ζ => ?_)
      simp only [inner_add_right, inner_sub_right]; ring
    change Q a c = _
    have : ⟪a+c, a+c⟫-⟪a-c, a-c⟫ = 4*⟪a, c⟫ := by
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_comm a c]; ring
    rw [h₁, h₂, ← mul_sub, this] at p
    linarith

theorem bell_second {m : ℝ} (hm : ∀ a c : W, ∫ ζ, bell (‖ζ‖^2)*(⟪ζ, a⟫*⟪ζ, c⟫) = m*⟪a, c⟫) (a : W) : ∫ ζ : W, bell (‖ζ‖^2) • (⟪ζ, a⟫ • ζ) = m • a := by
  refine ext_inner_right ℝ fun c => ?_
  have h := integral_inner (𝕜 := ℝ) (bell_int (W := W) (u := fun ζ => ⟪ζ, a⟫ • ζ) (by fun_prop)) c
  rw [real_inner_comm, ← h, real_inner_smul_left, ← hm]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  simp only [real_inner_smul_right, real_inner_comm ζ c]
end HarmonicMaps
