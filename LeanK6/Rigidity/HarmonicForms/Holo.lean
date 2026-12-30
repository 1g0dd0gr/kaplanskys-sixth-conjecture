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

public import LeanK6.Rigidity.HarmonicForms.Net
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

set_option autoImplicit false

/-! §4.1. The second order operator of a Hermitian metric under a
holomorphic change of coordinates. The trace of the second derivative of a
holomorphic map vanishes, so that no first order term appears. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

section Compose
variable {W W' V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem hess_deriv {u : W → V} {x : W} (h : ContDiffAt ℝ 2 u x) :
    HasFDerivAt (fderiv ℝ u) (hess u x) x :=
  ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt

/-- The second derivative of a composition. -/
theorem hess_comp {v : W' → V} {φ : W → W'} {z : W} (hv : ContDiffAt ℝ 2 v (φ z))
    (hφ : ContDiffAt ℝ 2 φ z) (ξ η : W) : hess (v ∘ φ) z ξ η =
      hess v (φ z) (fderiv ℝ φ z ξ) (fderiv ℝ φ z η)+fderiv ℝ v (φ z) (hess φ z ξ η) := by
  have dφ := hφ.differentiableAt (by simp)
  have e : fderiv ℝ (v ∘ φ) =ᶠ[𝓝 z] fun y => (fderiv ℝ v (φ y)).comp (fderiv ℝ φ y) := by
    filter_upwards [hφ.eventually two_finite,hφ.continuousAt.eventually (hv.eventually two_finite)]
      with y h₁ h₂
    exact fderiv_comp y (h₂.differentiableAt (by simp)) (h₁.differentiableAt (by simp))
  have d₁ : HasFDerivAt (fun y => fderiv ℝ v (φ y)) ((hess v (φ z)).comp (fderiv ℝ φ z)) z :=
    (hess_deriv hv).comp z dφ.hasFDerivAt
  have d := d₁.clm_comp (hess_deriv hφ)
  rw [hess,e.fderiv_eq,d.fderiv]
  change fderiv ℝ v (φ z) (hess φ z ξ η)+hess v (φ z) (fderiv ℝ φ z ξ) (fderiv ℝ φ z η) = _
  exact add_comm _ _
end Compose

variable {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']

theorem real_inner_def (v w : E) : ⟪v,w⟫ = (inner ℂ v w).re := rfl

theorem fderiv_holo {φ : E → E'} {z : E} (h : ContDiffAt ℂ 2 φ z) :
    fderiv ℝ φ =ᶠ[𝓝 z] fun y => (fderiv ℂ φ y).restrictScalars ℝ := by
  filter_upwards [h.eventually (by norm_num)] with y hy
  exact (hy.differentiableAt (by simp)).fderiv_restrictScalars ℝ

/-- The second derivative of a holomorphic map is complex bilinear. -/
theorem hess_holo {φ : E → E'} {z : E} (h : ContDiffAt ℂ 2 φ z) (v w : E) :
    hess φ z v w = fderiv ℂ (fderiv ℂ φ) z v w := by
  have d : HasFDerivAt (fderiv ℂ φ) (fderiv ℂ (fderiv ℂ φ) z) z :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have d' := d.restrictScalars ℝ
  have e := ((ContinuousLinearMap.restrictScalarsL ℂ E E' ℝ ℝ).hasFDerivAt.comp z d').fderiv
  rw [hess,(fderiv_holo h).fderiv_eq]
  have := congrArg (fun T : E →L[ℝ] E →L[ℝ] E' => T v w) e
  exact this

theorem hess_turn {φ : E → E'} {z : E} (h : ContDiffAt ℂ 2 φ z) (v w : E) :
    hess φ z (Complex.I • v) (Complex.I • w) = -hess φ z v w := by
  rw [hess_holo h,hess_holo h,map_smul,map_smul,smul_apply,smul_smul,Complex.I_mul_I,neg_one_smul]

/-- A complex linear operator as a real operator. -/
abbrev re (b : E →L[ℂ] E) : E →L[ℝ] E := b.restrictScalars ℝ

/-- Multiplication by the imaginary unit preserves frames of complex operators. -/
theorem Frame.turn {κ : Type*} [Fintype κ] {b : E →L[ℂ] E} {ξ : κ → E} (h : Frame (re b) ξ) :
    Frame (re b) (fun k => Complex.I • ξ k) := by
  intro v
  have e : ∀ k, ⟪Complex.I • ξ k,v⟫ = ⟪ξ k,-(Complex.I • v)⟫ := fun k => by
    rw [real_inner_def,real_inner_def,inner_smul_left,inner_neg_right,inner_smul_right,
      Complex.conj_I,neg_mul]
  have s : ∀ k, ⟪Complex.I • ξ k,v⟫ • Complex.I • ξ k =
      Complex.I • (⟪ξ k,-(Complex.I • v)⟫ • ξ k) := fun k => by rw [e,smul_comm]
  simp_rw [s]
  rw [← Finset.smul_sum,h]
  change Complex.I • b (-(Complex.I • v)) = b v
  rw [map_neg,map_smul,smul_neg,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]

/-- The image of a frame. -/
theorem Frame.push {κ : Type*} [Fintype κ] {b : E →L[ℂ] E} {ξ : κ → E} (h : Frame (re b) ξ)
    (D : E →L[ℂ] E') :
    Frame (re (D.comp (b.comp (ContinuousLinearMap.adjoint D)))) (fun k => D (ξ k)) := by
  intro v
  have e : ∀ k, ⟪D (ξ k),v⟫ • D (ξ k) =
      D.restrictScalars ℝ (⟪ξ k,ContinuousLinearMap.adjoint D v⟫ • ξ k) := fun k => by
    rw [map_smul,real_inner_def,real_inner_def,ContinuousLinearMap.adjoint_inner_right]; rfl
  simp_rw [e]
  rw [← map_sum,h]; rfl

/-- The trace of the second derivative of a holomorphic map vanishes. -/
theorem trace_holo {φ : E → E'} {z : E} (h : ContDiffAt ℂ 2 φ z) {κ : Type*} [Fintype κ]
    {b : E →L[ℂ] E} {ξ : κ → E} (f : Frame (re b) ξ) : ∑ k, hess φ z (ξ k) (ξ k) = 0 := by
  have h₁ := f.trace (stdOrthonormalBasis ℝ E) (hess φ z)
  have h₂ := f.turn.trace (stdOrthonormalBasis ℝ E) (hess φ z)
  rw [← h₁] at h₂
  simp_rw [hess_turn h] at h₂
  rw [Finset.sum_neg_distrib] at h₂
  have h₃ : (2 : ℝ) • ∑ k, hess φ z (ξ k) (ξ k) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h₂]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h₃).resolve_left two_ne_zero

/-- The operator under a holomorphic change of coordinates. -/
theorem trace_change {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : E → E'} {z : E}
    (h : ContDiffAt ℂ 2 φ z) {b : E →L[ℂ] E} {b' : E' →L[ℂ] E'}
    (symm : ∀ v w, inner ℂ (b v) w = inner ℂ v (b w)) (pos : ∀ v, 0 ≤ (inner ℂ (b v) v).re)
    (e : b' = (fderiv ℂ φ z).comp (b.comp (ContinuousLinearMap.adjoint (fderiv ℂ φ z))))
    {v : E' → V} (hv : ContDiffAt ℝ 2 v (φ z)) :
    tr₂ (re b) (hess (v ∘ φ) z) = tr₂ (re b') (hess v (φ z)) := by
  obtain ⟨ξ,hξ⟩ := exists_frame (q := re b) (fun v w => congrArg Complex.re (symm v w)) pos
  have p := hξ.push (fderiv ℂ φ z)
  rw [← e] at p
  have d : fderiv ℝ φ z = (fderiv ℂ φ z).restrictScalars ℝ := (fderiv_holo h).self_of_nhds
  rw [tr₂,tr₂,← hξ.trace,← p.trace]
  simp_rw [hess_comp hv (h.restrict_scalars ℝ)]
  rw [Finset.sum_add_distrib,← map_sum,trace_holo h hξ,map_zero,add_zero,d]
  rfl

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
