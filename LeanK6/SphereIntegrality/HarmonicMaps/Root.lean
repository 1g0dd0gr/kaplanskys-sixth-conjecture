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

public import LeanK6.Rigidity.HarmonicForms.Density
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The square root of a metric near the identity -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped ContDiff

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem exists_root {S : W → W →L[ℝ] W} {r₀ : ℝ} (r₀0 : 0 < r₀) (sS : ContDiffOn ℝ ∞ S (ball 0 r₀)) (S0 : S 0 = 1)
    (sym : ∀ z ∈ ball (0 : W) r₀, ContinuousLinearMap.adjoint (S z) = S z) : ∃ (r : ℝ) (τ : W → W →L[ℝ] W), 0 < r ∧ r ≤ r₀ ∧ ContDiffOn ℝ ∞ τ (ball 0 r) ∧
      τ 0 = 1 ∧ ∀ z ∈ ball (0 : W) r, τ z*τ z = S z ∧ ContinuousLinearMap.adjoint (τ z) = τ z ∧ ‖τ z-1‖ ≤ 1/2 ∧ 0 < (τ z).det := by
  let f (X : W →L[ℝ] W) : W →L[ℝ] W := X*X
  have sf : ContDiff ℝ ω f := contDiff_id.mul contDiff_id
  let f' : (W →L[ℝ] W) ≃L[ℝ] (W →L[ℝ] W) := ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)
  have hf' : HasFDerivAt f (f' : (W →L[ℝ] W) →L[ℝ] (W →L[ℝ] W)) 1 := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) (1 : W →L[ℝ] W)).mul' (hasFDerivAt_id (𝕜 := ℝ) (1 : W →L[ℝ] W))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun X => ?_)
    change (1 : W →L[ℝ] W)*X+X*1 = (2 : ℝ) • X
    rw [one_mul, mul_one, two_smul]
  have cf : ContDiffAt ℝ ω f 1 := sf.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have st := cf.hasStrictFDerivAt hf' hn
  let k := st.localInverse f f' 1
  have f1 : f 1 = 1 := mul_one 1
  have k1 : k 1 = 1 := by have := st.localInverse_apply_image; rwa [f1] at this
  have sk : ContDiffAt ℝ ω k 1 := by have := cf.to_localInverse hf' hn; rwa [f1] at this
  have ri : ∀ᶠ T in 𝓝 (1 : W →L[ℝ] W), f (k T) = T := by have := st.eventually_right_inverse; rwa [f1] at this
  have li : ∀ᶠ X in 𝓝 (1 : W →L[ℝ] W), k (f X) = X := st.eventually_left_inverse
  have cS : ContinuousAt S 0 := sS.continuousOn.continuousAt (ball_mem_nhds _ r₀0)
  have ck : ContinuousAt (fun z => k (S z)) 0 := ContinuousAt.comp (g := k) (by rw [S0]; exact sk.continuousAt) cS
  have l₁ : ∀ᶠ z in 𝓝 0, k (f (ContinuousLinearMap.adjoint (k (S z)))) = ContinuousLinearMap.adjoint (k (S z)) := by
    have c : Tendsto (fun z => ContinuousLinearMap.adjoint (k (S z))) (𝓝 0) (𝓝 1) := by
      have := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := W) (F := W)).continuous.continuousAt.comp ck
      have e : ContinuousLinearMap.adjoint (k (S 0)) = 1 := by rw [S0, k1]; exact ContinuousLinearMap.star_eq_adjoint (1 : W →L[ℝ] W) ▸ star_one _
      have this : Tendsto (fun z => ContinuousLinearMap.adjoint (k (S z))) (𝓝 0) (𝓝 (ContinuousLinearMap.adjoint (k (S 0)))) := this
      rwa [e] at this
    exact c.eventually li
  have l₂ : ∀ᶠ z in 𝓝 0, f (k (S z)) = S z := cS.eventually (by rw [S0]; exact ri)
  have l₃ : ∀ᶠ z in 𝓝 0, ‖k (S z)-1‖ ≤ 1/2 := by
    have := ck (by beta_reduce; rw [S0, k1]; exact closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 1/2))
    filter_upwards [this] with z hz using mem_closedBall_iff_norm.mp hz
  have l₄ : ∀ᶠ z in 𝓝 0, 0 < (k (S z)).det := by
    have c : ContinuousAt (fun z => (k (S z)).det) 0 := (det_smooth.continuous.continuousAt).comp ck
    refine c.eventually (lt_mem_nhds ?_)
    beta_reduce
    rw [S0, k1, det_one']; exact one_pos
  have l₅ : ∀ᶠ z in 𝓝 0, ∃ u ∈ 𝓝 (S z), ContDiffOn ℝ ∞ k u := by
    obtain ⟨u, hu, su⟩ := (sk.eventually (by simp)).exists_mem
    obtain ⟨v, hv, ov, v1⟩ := _root_.mem_nhds_iff.mp hu
    have : ∀ᶠ z in 𝓝 0, S z ∈ v := cS.eventually (by rw [S0]; exact ov.mem_nhds v1)
    filter_upwards [this] with z hz
    exact ⟨v, ov.mem_nhds hz, fun x hx => ((su x (hv hx)).of_le le_top).contDiffWithinAt⟩
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff_ball.mp ((((l₁.and l₂).and l₃).and l₄).and l₅)
  have b₀ : ball (0 : W) (min r r₀) ⊆ ball 0 r₀ := ball_subset_ball (min_le_right _ _)
  refine ⟨min r r₀, fun z => k (S z), lt_min r0 r₀0, min_le_right _ _, fun z hz => ?_, by beta_reduce; rw [S0, k1], fun z hz => ?_⟩
  · obtain ⟨-, u, hu, su⟩ := hr z (ball_subset_ball (min_le_left _ _) hz)
    exact ((su.contDiffAt hu).comp z (sS.contDiffAt (isOpen_ball.mem_nhds (b₀ hz)))).contDiffWithinAt
  · obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, -⟩ := hr z (ball_subset_ball (min_le_left _ _) hz)
    refine ⟨h₂, ?_, h₃, h₄⟩
    have e : f (ContinuousLinearMap.adjoint (k (S z))) = S z := by
      have : f (ContinuousLinearMap.adjoint (k (S z))) = ContinuousLinearMap.adjoint (f (k (S z))) :=
        (ContinuousLinearMap.adjoint_comp (k (S z)) (k (S z))).symm
      rw [this, h₂, sym z (b₀ hz)]
    rw [← h₁, e]

/-- The density of a square. -/
theorem dens_sq {T : W →L[ℝ] W} (h : 0 < T.det) : dens (T*T) = T.det⁻¹ := by
  rw [dens, det_mul', abs_mul_self, Real.sqrt_mul_self h.le]

/-- Bounds for an operator near the identity. -/
theorem near_one {T : W →L[ℝ] W} (h : ‖T-1‖ ≤ 1/2) : ‖T‖ ≤ 2 ∧ ∃ T' : W →L[ℝ] W, ‖T'‖ ≤ 2 ∧ (∀ y, T (T' y) = y) ∧ ∀ y, T' (T y) = y := by
  have n (v : W) : ‖T v-v‖ ≤ 1/2*‖v‖ := (T-1).le_of_opNorm_le h v
  have l (v : W) : 1/2*‖v‖ ≤ ‖T v‖ := by
    have := norm_sub_norm_le v (T v)
    rw [norm_sub_rev] at this
    linarith [n v]
  constructor
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    have := norm_sub_norm_le (T v) v
    linarith [n v, norm_nonneg v]
  have inj : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun v hv => by
    have := l v
    rw [hv, norm_zero] at this
    exact norm_le_zero_iff.mp (by linarith)
  have u : IsUnit T := ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨inj, (LinearMap.injective_iff_surjective (f := T.toLinearMap)).mp inj⟩
  have r (y : W) : T (Ring.inverse T y) = y := congrArg (fun X : W →L[ℝ] W => X y) (Ring.mul_inverse_cancel _ u)
  refine ⟨Ring.inverse T, ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_, r,
    fun y => congrArg (fun X : W →L[ℝ] W => X y) (Ring.inverse_mul_cancel _ u)⟩
  have := l (Ring.inverse T v)
  rw [r] at this
  linarith
end HarmonicMaps
