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

public import LeanK6.Rigidity.HarmonicForms.Stokes
public import LeanK6.Rigidity.HarmonicForms.Natural
public import LeanK6.SphereIntegrality.HarmonicMaps.Root

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Constant one-forms in a holomorphic chart of a Kähler manifold are coclosed -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped ContDiff RealInnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] (A : ClosedHermitianForm Γ X)

/-- The inverse of the metric in the chart at a point. -/
def cometric (p : X) (z : A.E) : A.E →L[ℝ] A.E := re (A.a p z)

theorem cometric_smooth (p : X) : ContDiffOn ℝ ∞ (cometric A p) (ball 0 (A.r p)) := A.re_smooth p

theorem cometric_zero (p : X) : cometric A p 0 = 1 := by rw [cometric, A.one]; rfl

theorem cometric_adjoint (p : X) {z : A.E} (hz : z ∈ ball (0 : A.E) (A.r p)) : ContinuousLinearMap.adjoint (cometric A p z) = cometric A p z := by
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_def, real_inner_def]
  exact congrArg Complex.re (A.symm p z hz v w).symm

theorem cometric_det (p : X) {z : A.E} (hz : z ∈ ball (0 : A.E) (A.r p)) : (cometric A p z).det ≠ 0 := by
  refine ClosedHermitianForm.det_of_inj fun v hv => ?_
  by_contra v0
  have h := A.posdef p z hz v v0
  have : A.a p z v = 0 := hv
  rw [this, inner_zero_left] at h
  exact lt_irrefl _ h

theorem current_smooth (p : X) (l : A.E →L[ℝ] ℝ) : ContDiffOn ℝ ∞ (fun z => current (cometric A p z) l) (ball 0 (A.r p)) := by
  have h : ContDiffOn ℝ ∞ (fun z => dens (cometric A p z)) (ball 0 (A.r p)) := fun z hz =>
    ((dens_smooth (cometric_det A p hz)).comp z ((cometric_smooth A p).contDiffAt (isOpen_ball.mem_nhds hz))).contDiffWithinAt
  exact h.smul ((cometric_smooth A p).clm_apply contDiffOn_const)

theorem coclosed (p : X) {z₀ : A.E} (hz : z₀ ∈ ball (0 : A.E) (A.r p)) (l : A.E →L[ℝ] ℝ) :
    trL A.E (fderiv ℝ (fun z => current (cometric A p z) l) z₀) = 0 := by
  let q := A.c p z₀
  have h0 : (0 : A.E) ∈ ball 0 (A.r q) := mem_ball_self (A.pos q)
  obtain ⟨φ, N, oN, yN, sN, φy, sφ, mφ, eq, law⟩ := A.change q p 1 0 h0 z₀ hz (by rw [A.centre, one_smul])
  have sz : ∀ w ∈ N, ContDiffAt ℂ ∞ φ w := fun w hw => sφ.contDiffAt (oN.mem_nhds hw)
  have surj : Function.Surjective (fderiv ℂ φ z₀).toLinearMap := by
    intro v
    have b := law z₀ yN
    rw [φy,A.one] at b
    exact ⟨A.a p z₀ (ContinuousLinearMap.adjoint (fderiv ℂ φ z₀) v),
      DFunLike.congr_fun b.symm v⟩
  let L := (LinearEquiv.ofBijective (fderiv ℂ φ z₀).toLinearMap
    ⟨LinearMap.injective_iff_surjective.mpr surj,surj⟩).toContinuousLinearEquiv
  have dL : HasFDerivAt φ L.toContinuousLinearMap z₀ :=
    ((sz z₀ yN).differentiableAt (by simp)).hasFDerivAt
  have m : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have st := (sz z₀ yN).hasStrictFDerivAt dL m
  let χ := st.localInverse φ L z₀
  have sw : ContDiffAt ℂ ∞ χ 0 := by
    rw [← φy]
    exact (sz z₀ yN).to_localInverse dL m
  have dφ : ∀ z ∈ N, fderiv ℝ φ z = re (fderiv ℂ φ z) := fun z hz => (fderiv_holo ((sz z hz).of_le (by norm_num))).self_of_nhds
  have cφ : ContinuousAt φ z₀ := (sz z₀ yN).continuousAt
  have inv : ∀ᶠ z in 𝓝 z₀, χ (φ z) = z := st.eventually_left_inverse
  have cχ : ∀ᶠ z in 𝓝 (0:A.E), ContDiffAt ℂ 1 χ z :=
    (sw.of_le (by norm_num)).eventually (by simp)
  have ha : ∀ z ∈ N, cometric A q (φ z) = fderiv ℝ φ z*(cometric A p z*ContinuousLinearMap.adjoint (fderiv ℝ φ z)) := by
    intro z hz
    rw [dφ z hz, ClosedHermitianForm.re_adjoint, cometric, law z hz]; rfl
  have b1 : cometric A q (φ z₀) = 1 := by rw [φy, cometric_zero]
  have b2 : HasFDerivAt (cometric A q) (0 : A.E →L[ℝ] A.E →L[ℝ] A.E) (φ z₀) := by
    rw [φy]
    have d := (((A.smooth q).contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
    rw [A.flat] at d
    exact ((ContinuousLinearMap.restrictScalarsL ℂ A.E A.E ℝ ℝ).hasFDerivAt.comp 0 d).congr_fderiv (ContinuousLinearMap.comp_zero _)
  let Y (w : A.E) : A.E →L[ℝ] ℝ := l.comp (fderiv ℝ χ w)
  have dχ : HasFDerivAt (fderiv ℝ χ) (hess χ 0) 0 :=
    (((sw.restrict_scalars ℝ).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have dY : HasFDerivAt Y ((ContinuousLinearMap.compL ℝ A.E A.E ℝ l).comp (hess χ 0)) 0 :=
    (ContinuousLinearMap.compL ℝ A.E A.E ℝ l).hasFDerivAt.comp 0 dχ
  have hy : ∀ᶠ z in 𝓝 z₀, l = (Y (φ z)).comp (fderiv ℝ φ z) := by
    filter_upwards [inv.eventually_nhds, oN.mem_nhds yN, cφ.eventually (by rw [φy]; exact cχ)] with z h₁ h₂ h₃
    have d₁ : HasFDerivAt φ (fderiv ℝ φ z) z := (((sz z h₂).restrict_scalars ℝ).differentiableAt (by simp)).hasFDerivAt
    have d₂ : HasFDerivAt χ (fderiv ℝ χ (φ z)) (φ z) :=
      (((show ContDiffAt ℂ 1 χ (φ z) from h₃).restrict_scalars ℝ).differentiableAt (by simp)).hasFDerivAt
    have d₃ : (fderiv ℝ χ (φ z)).comp (fderiv ℝ φ z) = ContinuousLinearMap.id ℝ A.E :=
      (d₂.comp z d₁).unique ((hasFDerivAt_id z).congr_of_eventuallyEq h₁)
    simp only [Y]
    rw [ContinuousLinearMap.comp_assoc, d₃, ContinuousLinearMap.comp_id]
  have r := current_div (ψ := φ) (A := cometric A p) (b := cometric A q) (y := fun _ => l) (Y := Y) (x := z₀)
    (((sz z₀ yN).restrict_scalars ℝ).of_le (by norm_num)) ((ha z₀ yN).symm.trans b1)
    (by filter_upwards [oN.mem_nhds yN] with z hz using ha z hz) hy b1 b2 (by rw [φy]; exact dY.differentiableAt)
    (((current_smooth A p l).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
  rw [r, φy, dY.fderiv]
  have t : ∑ k, l (hess χ 0 (stdOrthonormalBasis ℝ A.E k) (stdOrthonormalBasis ℝ A.E k)) = 0 := by
    rw [← map_sum]
    have := trace_holo (sw.of_le (by norm_num)) (LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm.frame_one (W := A.E))
    exact (congrArg l this).trans (map_zero l)
  exact (congrArg _ t).trans (mul_zero _)
end HarmonicMaps
