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

public import LeanK6.SphereIntegrality.HarmonicMaps.Removable
public import LeanK6.Rigidity.HarmonicForms.Holo

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Weakly holomorphic functions are holomorphic and smooth -/
noncomputable section
namespace HarmonicMaps
open MeasureTheory Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff NNReal Convolution Real

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The complex derivative depends smoothly on the real derivative. -/
theorem exists_back {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] :
    ∃ T : (E →L[ℝ] F) →L[ℝ] (E →L[ℂ] F), ∀ L : E →L[ℂ] F, T (L.restrictScalars ℝ) = L := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  let R : (E →L[ℂ] F) →ₗ[ℝ] (E →L[ℝ] F) := (ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ).toLinearMap
  obtain ⟨T, hT⟩ := R.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr fun L L' h => by
    ext v
    exact congrArg (fun S : E →L[ℝ] F => S v) h)
  exact ⟨LinearMap.toContinuousLinearMap T, fun L => LinearMap.congr_fun hT L⟩

/-- A real smooth function with complex linear derivative is complex smooth. -/
theorem holo_nat (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U : Set E} {f : E → F}, IsOpen U → ContDiffOn ℝ ∞ f U → DifferentiableOn ℂ f U → ContDiffOn ℂ n f U := by
  induction n with
  | zero => intro F _ _ _ U f _ s _; exact contDiffOn_zero.mpr s.continuousOn
  | succ n ih =>
    intro F _ _ _ U f oU s d
    rw [show ((n+1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω)+1 by push_cast; rfl, contDiffOn_succ_iff_fderiv_of_isOpen oU]
    refine ⟨d, by simp, ?_⟩
    obtain ⟨T, hT⟩ := exists_back (E := E) (F := F)
    have e : ∀ z ∈ U, fderiv ℂ f z = T (fderiv ℝ f z) := fun z hz => by
      rw [(d.differentiableAt (oU.mem_nhds hz)).fderiv_restrictScalars ℝ, hT]
    have s' : ContDiffOn ℝ ∞ (fderiv ℂ f) U :=
      (T.contDiff.comp_contDiffOn (s.fderiv_of_isOpen oU (by simp))).congr e
    refine ih oU s' fun z hz => DifferentiableAt.differentiableWithinAt ?_
    have sz := s.contDiffAt (oU.mem_nhds hz)
    have dz := ((s'.contDiffAt (oU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    set H := fderiv ℝ (fderiv ℂ f) z
    have d₂ : HasFDerivAt (fderiv ℝ f) ((ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ).comp H) z := by
      refine ((ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ).hasFDerivAt.comp z dz).congr_of_eventuallyEq ?_
      filter_upwards [oU.mem_nhds hz] with y hy
      exact (d.differentiableAt (oU.mem_nhds hy)).fderiv_restrictScalars ℝ
    have sym (v w : E) : H v w = H w v := by
      have := (sz.isSymmSndFDerivAt (by simp)).eq v w
      rw [d₂.fderiv] at this
      exact this
    let L : E →L[ℂ] (E →L[ℂ] F) :=
      { toFun := H
        map_add' := H.map_add
        map_smul' := fun a v => by
          ext w
          rw [RingHom.id_apply, smul_apply, sym, map_smul, sym]
        cont := H.continuous }
    exact (hasFDerivAt_of_restrictScalars ℝ (f' := L) dz (by ext v; rfl)).differentiableAt

theorem holo_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U : Set E} {f : E → F} (oU : IsOpen U) (s : ContDiffOn ℝ ∞ f U) (d : DifferentiableOn ℂ f U) {z : E}
    (hz : z ∈ U) : ContDiffAt ℂ ∞ f z :=
  (contDiffOn_infty.mpr fun n => holo_nat n oU s d).contDiffAt (oU.mem_nhds hz)

variable [MeasurableSpace E] [BorelSpace E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- Weyl's lemma for the Cauchy–Riemann equation. -/
theorem weak_holo {f : E → F} {z₀ : E} {R B : ℝ} (R0 : 0 < R) (int : Integrable f) (bf : ∀ z, ‖f z‖ ≤ B)
    (cf : ContinuousOn f (ball z₀ R)) (weak : ∀ τ : E → ℝ, ContDiff ℝ ∞ τ → HasCompactSupport τ →
      tsupport τ ⊆ ball z₀ R → ∀ w, ∫ z, dbar τ z w • f z = 0) {z : E} (hz : z ∈ ball z₀ (R/2)) :
    ContDiffAt ℂ ∞ f z := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have B0 : 0 ≤ B := (norm_nonneg _).trans (bf 0)
  have ker {κ : E → ℝ} {r : ℝ} (hκ : ∀ t, r < ‖t‖ → κ t = 0) (z : E) :
      tsupport (fun y => κ (z-y)) ⊆ closedBall z r := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    rw [mem_closedBall_iff_norm, ← not_lt]
    exact fun h => hy (hκ _ (by rwa [norm_sub_rev]))
  have holo {κ : E → ℝ} (sκ : ContDiff ℝ ∞ κ) (cκ : HasCompactSupport κ) {r : ℝ} (hκ : ∀ t, r < ‖t‖ → κ t = 0)
      {z : E} (hz : closedBall z r ⊆ ball z₀ R) : DifferentiableAt ℂ (blur volume κ f) z := by
    refine blur_holo volume sκ cκ int fun w => ?_
    refine weak _ (sκ.comp (contDiff_const.sub contDiff_id)) ?_ ((ker hκ z).trans hz) w
    exact (isCompact_closedBall z r).of_isClosed_subset (isClosed_tsupport _) (ker hκ z)
  obtain ⟨κ, sκ, cκ, hκ, rad, one⟩ := exists_radial (E := E) (r := R/4) (by positivity)
  have room {z : E} (hz : z ∈ ball z₀ (R/2)) {y : E} (hy : y ∈ closedBall z (R/4)) {r : ℝ} (hr : r ≤ R/8) :
      closedBall y r ⊆ ball z₀ R := fun x hx => by
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hy hx
    linarith [dist_triangle x y z₀, dist_triangle y z z₀]
  have same : ∀ z ∈ ball z₀ (R/2), f z = blur volume κ f z := by
    intro z hz
    let ρ (n : ℕ) : ContDiffBump (0 : E) := ⟨step n*(R/8)/2, step n*(R/8), by have := step_pos n; positivity,
      by have := step_pos n; have : 0 < step n*(R/8) := by positivity
         linarith⟩
    have out : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0) := step_lim (R/8)
    let v (n : ℕ) : E → F := blur volume ((ρ n).normed volume) f
    have cv (n) : Continuous (v n) := ((ρ n).hasCompactSupport_normed.contDiff_convolution_left _
      ((ρ n).contDiff_normed (n := 1)) int.locallyIntegrable).continuous
    have bv (n) (y) : ‖v n y‖ ≤ B := by
      have e : v n y = ∫ t, (ρ n).normed volume t • f (y-t) := rfl
      have one : ∫ t, (ρ n).normed volume t*B = B := by rw [integral_mul_const, (ρ n).integral_normed, one_mul]
      rw [e, ← one]
      refine norm_integral_le_of_norm_le ((ρ n).integrable_normed.mul_const _) (Eventually.of_forall fun t => ?_)
      rw [norm_smul, Real.norm_of_nonneg ((ρ n).nonneg_normed t)]
      exact mul_le_mul_of_nonneg_left (bf _) ((ρ n).nonneg_normed t)
    have dv (n) (y) (hy : y ∈ closedBall z (R/4)) : DifferentiableAt ℂ (v n) y := by
      refine holo (ρ n).contDiff_normed (ρ n).hasCompactSupport_normed (r := (ρ n).rOut) (fun t ht => ?_)
        (room hz hy (mul_le_of_le_one_left (by positivity) (step_le n)))
      refine image_eq_zero_of_notMem_tsupport fun m => ?_
      rw [(ρ n).tsupport_normed_eq, mem_closedBall_zero_iff] at m
      exact absurd m (not_le.mpr ht)
    have mean (n) : ∫ y, κ (z-y) • v n y = v n z := by
      have := radial_mean sκ.continuous cκ hκ rad (cv n) (dv n)
      rw [one, one_smul] at this
      rw [← this]
      exact (blur_apply volume κ (v n) z).symm
    have lim₁ : Tendsto (fun n => ∫ y, κ (z-y) • v n y) atTop (𝓝 (∫ y, κ (z-y) • f y)) := by
      refine tendsto_integral_of_dominated_convergence (fun y => ‖κ (z-y)‖*B) (fun n => ?_) ?_
        (fun n => Eventually.of_forall fun y => ?_) ?_
      · have := cv n
        have := sκ.continuous
        exact Continuous.aestronglyMeasurable (by fun_prop)
      · exact ((sκ.continuous.integrable_of_hasCompactSupport cκ).comp_sub_left z).norm.mul_const B
      · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (bv n y) (norm_nonneg _)
      · have := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := (volume : Measure E))
          (K := 2) out (Eventually.of_forall fun n => by
            change step n*(R/8) ≤ 2*(step n*(R/8)/2); linarith) int.locallyIntegrable
        filter_upwards [this] with y hy using hy.const_smul _
    have lim₂ : Tendsto (fun n => v n z) atTop (𝓝 (f z)) := by
      refine ContDiffBump.convolution_tendsto_right (φ := ρ) (g := fun _ => f) (k := fun _ => z) out
        (Eventually.of_forall fun _ => int.aestronglyMeasurable) ?_ tendsto_const_nhds
      have c : ContinuousAt f z := cf.continuousAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz))
      exact c.tendsto.comp tendsto_snd
    simp only [mean] at lim₁
    rw [blur_apply, tendsto_nhds_unique lim₁ lim₂]
  refine (holo_smooth isOpen_ball (cκ.contDiff_convolution_left _ sκ int.locallyIntegrable).contDiffOn
    (fun z hz => (holo sκ cκ hκ fun x hx => ?_).differentiableWithinAt) hz).congr_of_eventuallyEq ?_
  · exact room hz hx (r := 0) (by positivity) (mem_closedBall_self le_rfl)
  · filter_upwards [isOpen_ball.mem_nhds hz] with y hy using same y hy

/-- A continuously differentiable function with complex linear derivative is smooth. -/
theorem holo_up {f : E → F} {O : Set E} (oO : IsOpen O) (c : ∀ z ∈ O, ContDiffAt ℝ 1 f z)
    (d : ∀ z ∈ O, DifferentiableAt ℂ f z) {z : E} (hz : z ∈ O) : ContDiffAt ℂ ∞ f z := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have one : ∀ z ∈ O, ContDiffAt ℂ 1 f z := by
    have : ContDiffOn ℂ 1 f O := by
      rw [show (1 : ℕ∞ω) = 0+1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen oO]
      refine ⟨fun z hz => (d z hz).differentiableWithinAt, by simp, contDiffOn_zero.mpr ?_⟩
      obtain ⟨T, hT⟩ := exists_back (E := E) (F := F)
      have h : ContinuousOn (fderiv ℝ f) O := fun z hz =>
        ((c z hz).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
      exact (T.continuous.comp_continuousOn h).congr fun z hz => by
        change _ = T (fderiv ℝ f z)
        rw [(d z hz).fderiv_restrictScalars ℝ, hT]
    exact fun z hz => this.contDiffAt (oO.mem_nhds hz)
  obtain ⟨R, R0, hR⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (oO.mem_nhds hz)
  have cK := isCompact_closedBall z R
  have cf : ContinuousOn f (closedBall z R) := fun y hy => (one y (hR hy)).continuousAt.continuousWithinAt
  let f₀ := (closedBall z R).indicator f
  have same {y : E} (hy : y ∈ ball z R) : f₀ =ᶠ[𝓝 y] f := by
    filter_upwards [isOpen_ball.mem_nhds hy] with x hx using indicator_of_mem (ball_subset_closedBall hx) f
  have one₀ : ∀ y ∈ ball z R, ContDiffAt ℂ 1 f₀ y := fun y hy =>
    (one y (hR (ball_subset_closedBall hy))).congr_of_eventuallyEq (same hy)
  obtain ⟨B, hB⟩ := cK.exists_bound_of_continuousOn cf
  have b₀ (y) : ‖f₀ y‖ ≤ max B 0 := by
    by_cases hy : y ∈ closedBall z R
    · simp only [f₀, indicator_of_mem hy]; exact (hB y hy).trans (le_max_left _ _)
    · simp only [f₀, indicator_of_notMem hy, norm_zero]; exact le_max_right _ _
  have int : Integrable f₀ := (integrable_indicator_iff cK.measurableSet).mpr (cf.integrableOn_compact cK)
  have iK : interior (closedBall z R) = ball z R := interior_closedBall _ R0.ne'
  refine (weak_holo R0 int b₀ (fun y hy => (one₀ y hy).continuousAt.continuousWithinAt) (fun τ sτ kτ sub w => ?_)
    (mem_ball_self (half_pos R0))).congr_of_eventuallyEq (same (mem_ball_self R0)).symm
  refine weak_dbar volume (O := ball z R) (S := ∅) (K := closedBall z R) (by rw [iK, sdiff_empty]) cK (fun ε ε0 => ?_) one₀
    (le_max_right _ _) b₀ int sτ kτ (by rw [iK]; exact sub) w
  exact ⟨fun _ => 1, contDiff_const, fun _ => ⟨zero_le_one, le_rfl⟩, fun x hx => hx.1.elim, by simpa using ε0.le, by simpa using ε0.le⟩
end HarmonicMaps
