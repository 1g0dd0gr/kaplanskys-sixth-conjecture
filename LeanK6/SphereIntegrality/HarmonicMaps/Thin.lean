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

public import LeanK6.SphereIntegrality.HarmonicMaps.Quad
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Lipschitz functions across a small closed set

A Lipschitz function which is weakly subharmonic outside a set with small
cutoffs is weakly subharmonic everywhere. Its mollifications are smooth with
nonnegative Laplacian along every complex line, and its gradient is bounded
in the square mean by its supremum. -/
noncomputable section
namespace HarmonicMaps
open MeasureTheory Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff NNReal Convolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

/-- There are smooth cutoffs which vanish near `S` in the compact set `K`,
with small defect and small gradient in the mean. -/
def Thin (S K : Set E) : Prop := ∀ ε > 0, ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
  (∀ x ∈ S ∩ K, ∀ᶠ y in 𝓝 x, χ y = 0) ∧ ∫ x in K, (1-χ x) ∂μ ≤ ε ∧ ∫ x in K, ‖fderiv ℝ χ x‖ ∂μ ≤ ε

variable [FiniteDimensional ℂ E] [μ.IsAddHaarMeasure]

theorem deriv_smooth {σ : E → ℝ} (sσ : ContDiff ℝ ∞ σ) (e : E) :
    ContDiff ℝ ∞ fun z => fderiv ℝ σ z e :=
  (sσ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem deriv_support {σ : E → ℝ} (cσ : HasCompactSupport σ) (e : E) :
    HasCompactSupport fun z => fderiv ℝ σ z e :=
  (cσ.fderiv ℝ).comp_left (g := fun T : E →L[ℝ] ℝ => T e) (_root_.zero_apply e)

theorem line_integrable {u g : E → ℝ} {C : ℝ≥0} (lip : LipschitzWith C u) (cg : Continuous g)
    (sg : HasCompactSupport g) (e : E) : Integrable (fun z => lineDeriv ℝ u z e*g z) μ :=
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  (cg.integrable_of_hasCompactSupport sg).bdd_mul (aestronglyMeasurable_lineDeriv lip.continuous μ)
    (Eventually.of_forall fun _ => norm_lineDeriv_le_of_lipschitz ℝ lip)

/-- Integration by parts against a Lipschitz function. -/
theorem by_parts {u σ : E → ℝ} {C : ℝ≥0} (lip : LipschitzWith C u) (sσ : ContDiff ℝ ∞ σ)
    (cσ : HasCompactSupport σ) (w : E) : ∫ z, u z*lap σ z w ∂μ =
      -(∫ z, lineDeriv ℝ u z w*fderiv ℝ σ z w ∂μ+
        ∫ z, lineDeriv ℝ u z (Complex.I • w)*fderiv ℝ σ z (Complex.I • w) ∂μ) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have two : ContDiff ℝ ∞ (fderiv ℝ σ) := sσ.fderiv_right (by simp)
  have cc : Continuous (fderiv ℝ (fderiv ℝ σ)) := two.continuous_fderiv (by simp)
  have second (e x v : E) : fderiv ℝ (fun z => fderiv ℝ σ z e) x v = fderiv ℝ (fderiv ℝ σ) x v e := by
    have d := ((two.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt
    have := (d.clm_apply (hasFDerivAt_const e x)).fderiv
    rw [this]; simp
  have one (e : E) : ∫ z, u z*fderiv ℝ (fderiv ℝ σ) z e e ∂μ =
      -∫ z, lineDeriv ℝ u z e*fderiv ℝ σ z e ∂μ := by
    have sg := deriv_smooth sσ e
    have cg := deriv_support cσ e
    obtain ⟨D, hD⟩ := sg.lipschitzWith_of_hasCompactSupport cg (by simp)
    rw [lip.integral_lineDeriv_mul_eq hD cg e, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [((sg.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv, map_neg, second]
    ring
  have int (e : E) : Integrable (fun z => u z*fderiv ℝ (fderiv ℝ σ) z e e) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · have := lip.continuous
      fun_prop
    · refine HasCompactSupport.mul_left ?_
      exact ((cσ.fderiv ℝ).fderiv ℝ).comp_left (g := fun T : E →L[ℝ] E →L[ℝ] ℝ => T e e) (by simp)
  have : ∀ z, u z*lap σ z w = u z*fderiv ℝ (fderiv ℝ σ) z w w+
      u z*fderiv ℝ (fderiv ℝ σ) z (Complex.I • w) (Complex.I • w) := fun z => mul_add _ _ _
  rw [integral_congr_ae (Eventually.of_forall this), integral_add (int w) (int _), one, one]
  ring

/-- The weak inequality across a thin set. -/
theorem weak_extend {u : E → ℝ} {C : ℝ≥0} (lip : LipschitzWith C u) {S K : Set E} (cK : IsCompact K)
    (low : ∀ z ∈ K \ S, LowAt u z) (thin : Thin μ S K) {τ : E → ℝ} (sτ : ContDiff ℝ ∞ τ)
    (cτ : HasCompactSupport τ) (τ0 : ∀ z, 0 ≤ τ z) (sub : tsupport τ ⊆ K) (w : E) :
    0 ≤ ∫ z, u z*lap τ z w ∂μ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨B₁, h₁⟩ := sτ.continuous.bounded_above_of_compact_support cτ
  obtain ⟨B₂, h₂⟩ := (sτ.continuous_fderiv (by simp)).bounded_above_of_compact_support (cτ.fderiv ℝ)
  let B := max 0 (max B₁ B₂)
  have B0 : 0 ≤ B := le_max_left _ _
  have b₁ (z) : ‖τ z‖ ≤ B := (h₁ z).trans ((le_max_left _ _).trans (le_max_right _ _))
  have b₂ (z) : ‖fderiv ℝ τ z‖ ≤ B := (h₂ z).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine le_of_forall_pos_lt_add fun η η0 => ?_
  let M := (C : ℝ)*‖w‖*(B*‖w‖)
  have M0 : 0 ≤ M := by positivity
  obtain ⟨χ, sχ, h01, off, small, small'⟩ := thin (η/(4*(M+1))) (by positivity)
  have cχ := sχ.continuous
  have cχ' : Continuous (fderiv ℝ χ) := sχ.continuous_fderiv (by simp)
  let φ : E → ℝ := fun z => χ z*τ z
  have sφ : ContDiff ℝ ∞ φ := sχ.mul sτ
  have cφ : HasCompactSupport φ := cτ.mul_left
  have pos := LowAt.weak μ lip.continuous sφ cφ (fun z => mul_nonneg (h01 z).1 (τ0 z)) (fun z hz => by
    have zK := sub (tsupport_mul_subset_right hz)
    refine low z ⟨zK, fun zS => ?_⟩
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hz
    filter_upwards [off z ⟨zS, zK⟩] with y hy
    simp only [φ, hy, zero_mul, Pi.zero_apply]) w
  rw [by_parts μ lip sφ cφ] at pos
  rw [by_parts μ lip sτ cτ]
  have near (e : E) (he : ‖e‖ = ‖w‖) : ∫ z, lineDeriv ℝ u z e*fderiv ℝ τ z e ∂μ ≤
      ∫ z, lineDeriv ℝ u z e*fderiv ℝ φ z e ∂μ+M*(2*(η/(4*(M+1)))) := by
    have i₁ := line_integrable μ lip (deriv_smooth sτ e).continuous (deriv_support cτ e) e
    have i₂ := line_integrable μ lip (deriv_smooth sφ e).continuous (deriv_support cφ e) e
    rw [← sub_le_iff_le_add', ← integral_sub i₁ i₂]
    let G : E → ℝ := fun z => M*((1-χ z)+‖fderiv ℝ χ z‖)
    have iG : IntegrableOn G K μ := ContinuousOn.integrableOn_compact cK (by fun_prop)
    have eG : ∫ z, K.indicator G z ∂μ ≤ M*(2*(η/(4*(M+1)))) := by
      rw [integral_indicator cK.measurableSet, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ M0
      rw [integral_add]
      · linarith
      · exact ContinuousOn.integrableOn_compact cK (by fun_prop)
      · exact ContinuousOn.integrableOn_compact cK (by fun_prop)
    refine le_trans (Real.le_norm_self _) (le_trans (norm_integral_le_of_norm_le
      ((integrable_indicator_iff cK.measurableSet).mpr iG) (Eventually.of_forall fun z => ?_)) eG)
    have dφ : fderiv ℝ φ z e = χ z*fderiv ℝ τ z e+τ z*fderiv ℝ χ z e := by
      have := ((sχ.differentiable (by simp)).differentiableAt (x := z)).hasFDerivAt.mul
        ((sτ.differentiable (by simp)).differentiableAt (x := z)).hasFDerivAt
      rw [show fderiv ℝ φ z = _ from this.fderiv]; simp
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, ← mul_sub, norm_mul]
      have l := norm_lineDeriv_le_of_lipschitz ℝ lip (x₀ := z) (v := e)
      have r : ‖fderiv ℝ τ z e-fderiv ℝ φ z e‖ ≤ B*((1-χ z)+‖fderiv ℝ χ z‖)*‖w‖ := by
        have e₁ : fderiv ℝ τ z e-fderiv ℝ φ z e = (1-χ z)*fderiv ℝ τ z e-τ z*fderiv ℝ χ z e := by
          rw [dφ]; ring
        rw [e₁]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (h01 z).2)]
        have a₁ := (fderiv ℝ τ z).le_opNorm e
        have a₂ := (fderiv ℝ χ z).le_opNorm e
        have a₃ : ‖fderiv ℝ τ z‖*‖e‖ ≤ B*‖e‖ := mul_le_mul_of_nonneg_right (b₂ z) (norm_nonneg _)
        have a₄ : ‖τ z‖*‖fderiv ℝ χ z e‖ ≤ B*(‖fderiv ℝ χ z‖*‖e‖) :=
          mul_le_mul (b₁ z) a₂ (norm_nonneg _) B0
        have a₅ : (1-χ z)*‖fderiv ℝ τ z e‖ ≤ (1-χ z)*(B*‖e‖) :=
          mul_le_mul_of_nonneg_left (a₁.trans a₃) (sub_nonneg.mpr (h01 z).2)
        rw [← he]
        linarith
      rw [he] at l
      refine (mul_le_mul l r (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
      simp only [G, M]; ring
    · have zt : fderiv ℝ τ z = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun m => hz (sub (tsupport_fderiv_subset ℝ m))
      have z0 : τ z = 0 := image_eq_zero_of_notMem_tsupport fun m => hz (sub m)
      rw [indicator_of_notMem hz, dφ, zt, z0]; simp
  have n₁ := near w rfl
  have n₂ := near (Complex.I • w) (norm_turn w)
  have s : M*(2*(η/(4*(M+1)))) < η/2 := by
    have e : M*(2*(η/(4*(M+1)))) = η/2*(M/(M+1)) := by field_simp; ring
    rw [e]
    have : M/(M+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith
  linarith

section Soft
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Mollification. -/
def soft (ρ : ContDiffBump (0 : E)) (u : E → F) : E → F := ρ.normed μ ⋆[lsmul ℝ ℝ, μ] u

theorem soft_apply (ρ : ContDiffBump (0 : E)) (u : E → F) (z : E) :
    soft μ ρ u z = ∫ y, ρ.normed μ (z-y) • u y ∂μ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  exact convolution_lsmul_swap

theorem soft_smooth [CompleteSpace F] (ρ : ContDiffBump (0 : E)) {u : E → F} (hu : LocallyIntegrable u μ) :
    ContDiff ℝ ∞ (soft μ ρ u) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  exact ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed hu

theorem soft_near (ρ : ContDiffBump (0 : E)) {u : E → ℝ} {C : ℝ≥0} (lip : LipschitzWith C u) (z : E) :
    |soft μ ρ u z-u z| ≤ C*ρ.rOut := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  rw [← Real.dist_eq]
  refine ContDiffBump.dist_normed_convolution_le lip.continuous.aestronglyMeasurable fun x hx => ?_
  exact (lip.dist_le_mul x z).trans (mul_le_mul_of_nonneg_left (mem_ball.mp hx).le C.coe_nonneg)

/-- The kernel seen as a test function of the other variable. -/
theorem kernel (ρ : ContDiffBump (0 : E)) (z : E) : ContDiff ℝ ∞ (fun y => ρ.normed μ (z-y)) ∧
    HasCompactSupport (fun y => ρ.normed μ (z-y)) ∧
      tsupport (fun y => ρ.normed μ (z-y)) ⊆ closedBall z ρ.rOut := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have sub : tsupport (fun y => ρ.normed μ (z-y)) ⊆ closedBall z ρ.rOut := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    have : z-y ∈ Function.support (ρ.normed μ) := hy
    rw [ρ.support_normed_eq, mem_ball_zero_iff, ← norm_neg, neg_sub] at this
    exact mem_closedBall_iff_norm.mpr this.le
  exact ⟨ρ.contDiff_normed.comp (contDiff_const.sub contDiff_id),
    (isCompact_closedBall z _).of_isClosed_subset (isClosed_tsupport _) sub, sub⟩

/-- Mollifications have nonnegative Laplacians. -/
theorem soft_low (ρ : ContDiffBump (0 : E)) {u : E → ℝ} {C : ℝ≥0} (lip : LipschitzWith C u) {S K : Set E}
    (cK : IsCompact K) (low : ∀ z ∈ K \ S, LowAt u z) (thin : Thin μ S K) {z : E}
    (hz : closedBall z ρ.rOut ⊆ K) (w : E) : 0 ≤ lap (soft μ ρ u) z w := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨sφ, cφ, sub⟩ := kernel μ ρ z
  let φ : E → ℝ := fun y => ρ.normed μ (z-y)
  have swap (k : E) : ∫ y, u y*quad φ y k ∂μ = quad (soft μ ρ u) z k := by
    have five := integral_five μ k (f := fun q y => u y*φ (y+q)) (fun q => by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · have := lip.continuous
        have := sφ.continuous
        fun_prop
      · exact (cφ.comp_homeomorph (Homeomorph.addRight q)).mul_left) (g := fun y => u y*quad φ y k)
      fun y => by simp only [quad, add_zero, ← sub_eq_add_neg]; ring
    have at_ (q : E) : ∫ y, u y*φ (y+q) ∂μ = soft μ ρ u (z-q) := by
      rw [soft_apply]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [φ, smul_eq_mul]
      rw [mul_comm, sub_add_eq_sub_sub, sub_right_comm]
    simp only [at_, sub_zero, sub_neg_eq_add] at five
    rw [five, quad]; ring
  have a := quad_tendsto μ lip.continuous sφ cφ w
  have b := quad_tendsto_at ((soft_smooth μ ρ lip.continuous.locallyIntegrable).contDiffAt.of_le
    (by norm_cast) : ContDiffAt ℝ 2 (soft μ ρ u) z) w
  have e (n : ℕ) : ∫ y, u y*((step n^2)⁻¹*quad φ y (step n • w)) ∂μ =
      (step n^2)⁻¹*quad (soft μ ρ u) z (step n • w) := by
    rw [← swap, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  rw [← tendsto_nhds_unique (a.congr e) b]
  exact weak_extend μ lip cK low thin sφ cφ (fun y => ρ.nonneg_normed _) (sub.trans hz) w

/-- The derivative of a mollification. -/
theorem soft_deriv (ρ : ContDiffBump (0 : E)) {u : E → ℝ} {C : ℝ≥0} (lip : LipschitzWith C u) (z w : E) :
    fderiv ℝ (soft μ ρ u) z w = soft μ ρ (fun y => lineDeriv ℝ u y w) z := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨sφ, cφ, sub⟩ := kernel μ ρ z
  have d := ρ.hasCompactSupport_normed.hasFDerivAt_convolution_left (μ := μ) (lsmul ℝ ℝ)
    (ρ.contDiff_normed (n := 1) (μ := μ)) lip.continuous.locallyIntegrable z
  rw [show fderiv ℝ (soft μ ρ u) z = _ from d.fderiv, soft_apply, convolution_eq_swap]
  have cc : Continuous (fderiv ℝ (ρ.normed μ)) := (ρ.contDiff_normed (n := 1) (μ := μ)).continuous_fderiv one_ne_zero
  rw [ContinuousLinearMap.integral_apply]
  · obtain ⟨D, hD⟩ := sφ.lipschitzWith_of_hasCompactSupport cφ (by simp)
    have := lip.integral_lineDeriv_mul_eq (μ := μ) hD cφ w
    refine Eq.trans ?_ (this.symm.trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      beta_reduce
      rw [((sφ.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv]
      have h : HasFDerivAt (fun y => ρ.normed μ (z-y))
          ((fderiv ℝ (ρ.normed μ) (z-y)).comp (-ContinuousLinearMap.id ℝ E)) y :=
        (((ρ.contDiff_normed (n := 1) (μ := μ)).differentiable one_ne_zero) (z-y)).hasFDerivAt.comp y
          ((hasFDerivAt_id y).const_sub z)
      rw [h.fderiv]
      simp [precompL_apply]
    · exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · have := lip.continuous
      fun_prop
    · refine HasCompactSupport.intro (isCompact_closedBall z ρ.rOut) fun y hy => ?_
      have : fderiv ℝ (ρ.normed μ) (z-y) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun m => hy ?_
        have := tsupport_fderiv_subset ℝ m
        rwa [ρ.tsupport_normed_eq, mem_closedBall_zero_iff, ← norm_neg, neg_sub,
          ← mem_closedBall_iff_norm] at this
      rw [this, map_zero, _root_.zero_apply]
theorem soft_lip (ρ : ContDiffBump (0 : E)) {u : E → ℝ} {C : ℝ≥0} (lip : LipschitzWith C u) :
    LipschitzWith C (soft μ ρ u) := LipschitzWith.of_dist_le_mul fun z z' => by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have int (z : E) : Integrable (fun t => ρ.normed μ t*u (z-t)) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ρ.hasCompactSupport_normed.mul_right
    have := lip.continuous
    have := ρ.continuous_normed (μ := μ)
    fun_prop
  have e (z : E) : soft μ ρ u z = ∫ t, ρ.normed μ t*u (z-t) ∂μ := rfl
  rw [dist_eq_norm, e, e, ← integral_sub (int z) (int z')]
  have one : ∫ t, ρ.normed μ t*(C*dist z z') ∂μ = C*dist z z' := by
    rw [integral_mul_const, ρ.integral_normed, one_mul]
  rw [← one]
  refine norm_integral_le_of_norm_le (ρ.integrable_normed.mul_const _) (Eventually.of_forall fun t => ?_)
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (ρ.nonneg_normed t)]
  refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg_normed t)
  have := lip.dist_le_mul (z-t) (z'-t)
  rwa [dist_sub_right, dist_eq_norm] at this
end Soft
end HarmonicMaps
