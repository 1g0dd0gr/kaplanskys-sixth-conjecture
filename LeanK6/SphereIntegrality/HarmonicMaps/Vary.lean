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

public import LeanK6.SphereIntegrality.HarmonicMaps.Smooth
public import LeanK6.SphereIntegrality.HarmonicMaps.Maps

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The kernels at different centres

The normalized elliptic kernels change little with the operator (`ker_vary`),
their averages do not change affine functions (`mean_affine`), and the mean
value inequality of a subsolution in the normalized form (`sub_mean`). -/
noncomputable section
namespace HarmonicMaps
open MeasureTheory Filter Topology Metric Set Module
open scoped RealInnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem ker_even (τ : E →L[ℝ] E) (y : E) : ker μ τ (-y) = ker μ τ y := by
  simp only [ker, bump, map_neg, norm_neg]

/-- Averages with the kernel do not change affine functions. -/
theorem mean_affine {L : ℝ} {τ : E →L[ℝ] E} (k : Kernel μ L (ker μ τ)) (ℓ : E →L[ℝ] ℝ) (c t : ℝ) (x : E) :
    mean μ (ker μ τ) t (fun y => c+ℓ y) x = c+ℓ x := by
  have odd : ∫ y, ℓ y*ker μ τ y ∂μ = 0 := by
    have := integral_neg_eq_self (fun y => ℓ y*ker μ τ y) μ
    simp only [map_neg, ker_even, neg_mul, integral_neg] at this
    linarith
  have i₁ : Integrable (fun y => ker μ τ y) μ := k.cont.integrable_of_hasCompactSupport k.compact
  have i₂ : Integrable (fun y => ℓ y*ker μ τ y) μ :=
    (ℓ.continuous.mul k.cont).integrable_of_hasCompactSupport k.compact.mul_left
  have e (y : E) : (c+ℓ (x+t • y))*ker μ τ y = (c+ℓ x)*ker μ τ y+t*(ℓ y*ker μ τ y) := by
    rw [map_add, map_smul, smul_eq_mul]; ring
  simp only [mean, e]
  rw [integral_add (i₁.const_mul _) (i₂.const_mul _), integral_const_mul, integral_const_mul, odd, k.one]
  ring

/-- Operators near the identity. -/
def Near1 (τ : E →L[ℝ] E) : Prop := ∃ S : E →L[ℝ] E, (∀ y, τ (S y) = y) ∧ (∀ y, S (τ y) = y) ∧ ‖S‖ ≤ 2 ∧ ‖τ‖ ≤ 2

theorem Near1.half {τ : E →L[ℝ] E} (h : Near1 τ) {y : E} (hy : 1 ≤ ‖y‖) : 1/2 ≤ ‖τ y‖ := by
  obtain ⟨S, -, h₂, nS, -⟩ := h
  have : ‖y‖ ≤ 2*‖τ y‖ := by
    calc ‖y‖ = ‖S (τ y)‖ := by rw [h₂]
      _ ≤ ‖S‖*‖τ y‖ := S.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right nS (norm_nonneg _)
  linarith

theorem bump_near1 {τ : E →L[ℝ] E} (h : Near1 τ) : HasCompactSupport fun y => bump (τ y) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) fun y hy => bump_zero (h.half (by
    rw [mem_closedBall_zero_iff, not_le] at hy; exact hy.le))

variable [Nontrivial E]

/-- The masses are bounded below. -/
theorem mass_low : ∃ m > 0, ∀ τ : E →L[ℝ] E, Near1 τ → m ≤ ∫ y, bump (τ y) ∂μ := by
  have mp := bump_pos (E := E) μ
  let D := sSup ((fun τ : E →L[ℝ] E => |LinearMap.det τ.toLinearMap|) '' closedBall 0 2)
  have bd : BddAbove ((fun τ : E →L[ℝ] E => |LinearMap.det τ.toLinearMap|) '' closedBall 0 2) := by
    refine ((isCompact_closedBall _ _).image_of_continuousOn (Continuous.continuousOn ?_)).bddAbove
    exact continuous_abs.comp ContinuousLinearMap.continuous_det
  refine ⟨(D+1)⁻¹*∫ y : E, bump y ∂μ, ?_, fun τ h => ?_⟩
  · have : 0 ≤ D := (abs_nonneg _).trans (le_csSup bd ⟨0, by simp, rfl⟩)
    positivity
  obtain ⟨S, h₁, h₂, nS, nτ⟩ := h
  have p := abs_pos.mpr (det_unit h₁)
  rw [integral_linear μ τ (det_unit h₁) bump, abs_inv]
  refine mul_le_mul_of_nonneg_right (inv_anti₀ p ?_) mp.le
  exact (le_csSup bd ⟨τ, by simpa using nτ, rfl⟩).trans (by linarith)

/-- The masses depend on the operator in a Lipschitz way. -/
theorem bump_vary : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ τ' : E →L[ℝ] E, Near1 τ → Near1 τ' →
    ∫ y, |bump (τ' y)-bump (τ y)| ∂μ ≤ C*‖τ'-τ‖ ∧ |∫ y, bump (τ' y) ∂μ-∫ y, bump (τ y) ∂μ| ≤ C*‖τ'-τ‖ := by
  obtain ⟨Λ, hΛ⟩ := (bump_smooth (E := E)).lipschitzWith_of_hasCompactSupport bump_compact (by simp)
  let V := μ.real (closedBall (0 : E) 1)
  have cb := (bump_smooth (E := E)).continuous
  have ib {τ : E →L[ℝ] E} (h : Near1 τ) : Integrable (fun y => bump (τ y)) μ :=
    (cb.comp τ.continuous).integrable_of_hasCompactSupport (bump_near1 h)
  refine ⟨Λ*V, by positivity, fun τ τ' h h' => ?_⟩
  have iK : Integrable ((closedBall (0 : E) 1).indicator fun _ => Λ*‖τ'-τ‖) μ :=
    (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const measure_closedBall_lt_top.ne)
  have dif : ∫ y, |bump (τ' y)-bump (τ y)| ∂μ ≤ Λ*V*‖τ'-τ‖ := by
    refine (integral_mono (f := fun y => |bump (τ' y)-bump (τ y)|) ((ib h').sub (ib h)).abs iK fun y => ?_).trans_eq ?_
    · by_cases hy : y ∈ closedBall (0 : E) 1
      · rw [indicator_of_mem hy]
        have a := hΛ.dist_le_mul (τ' y) (τ y)
        rw [Real.dist_eq, dist_eq_norm, ← _root_.sub_apply] at a
        refine a.trans (mul_le_mul_of_nonneg_left ?_ Λ.2)
        exact ((τ'-τ).le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hy))
      · rw [indicator_of_notMem hy]
        rw [mem_closedBall_zero_iff, not_le] at hy
        simp only [bump_zero (h.half hy.le), bump_zero (h'.half hy.le), sub_zero, abs_zero, le_refl]
    · rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
      simp only [V]; ring
  refine ⟨dif, le_trans ?_ dif⟩
  rw [← integral_sub (ib h') (ib h)]
  exact abs_integral_le_integral_abs

/-- The kernels depend on the operator in a Lipschitz way. -/
theorem ker_vary : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ τ' : E →L[ℝ] E, Near1 τ → Near1 τ' →
    ∫ y, |ker μ τ' y-ker μ τ y| ∂μ ≤ C*‖τ'-τ‖ := by
  obtain ⟨C, C0, hC⟩ := bump_vary (E := E) μ
  have cb := (bump_smooth (E := E)).continuous
  have ib {τ : E →L[ℝ] E} (h : Near1 τ) : Integrable (fun y => bump (τ y)) μ :=
    (cb.comp τ.continuous).integrable_of_hasCompactSupport (bump_near1 h)
  obtain ⟨m, m0, hm⟩ := mass_low (E := E) μ
  refine ⟨2*m⁻¹*C, by positivity, fun τ τ' h h' => ?_⟩
  let M := ∫ y, bump (τ y) ∂μ
  let M' := ∫ y, bump (τ' y) ∂μ
  have M0 : 0 < M := m0.trans_le (hm τ h)
  have M'0 : 0 < M' := m0.trans_le (hm τ' h')
  obtain ⟨dif, dM⟩ := hC τ τ' h h'
  have idif : Integrable (fun y => |bump (τ' y)-bump (τ y)|) μ := ((ib h').sub (ib h)).abs
  have pt (y : E) : |ker μ τ' y-ker μ τ y| ≤ M⁻¹*(|M'-M| * (M'⁻¹*bump (τ' y)))+M⁻¹*|bump (τ' y)-bump (τ y)| := by
    have e : ker μ τ' y-ker μ τ y = -(M⁻¹*((M'-M)*(M'⁻¹*bump (τ' y))))+M⁻¹*(bump (τ' y)-bump (τ y)) := by
      change M'⁻¹*bump (τ' y)-M⁻¹*bump (τ y) = _
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_neg, abs_mul, abs_mul, abs_mul M⁻¹, abs_of_pos (inv_pos.mpr M0),
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr M'0.le) (bump_nonneg _))]
  have ik {τ : E →L[ℝ] E} (h : Near1 τ) : Integrable (ker μ τ) μ := (ib h).const_mul _
  have i₁ : Integrable (fun y => M⁻¹*(|M'-M| * (M'⁻¹*bump (τ' y)))) μ := (((ib h').const_mul M'⁻¹).const_mul _).const_mul _
  refine (integral_mono (f := fun y => |ker μ τ' y-ker μ τ y|) ((ik h').sub (ik h)).abs (i₁.add (idif.const_mul M⁻¹)) pt).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add i₁ (idif.const_mul M⁻¹),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  change M⁻¹*(|M'-M| * (M'⁻¹*M'))+_ ≤ _
  rw [inv_mul_cancel₀ M'0.ne', mul_one, ← mul_add]
  have im : M⁻¹ ≤ m⁻¹ := inv_anti₀ m0 (hm τ h)
  calc M⁻¹*(|M'-M|+∫ y, |bump (τ' y)-bump (τ y)| ∂μ) ≤ m⁻¹*(C*‖τ'-τ‖+C*‖τ'-τ‖) :=
        mul_le_mul im (add_le_add dM dif) (add_nonneg (abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)) (by positivity)
    _ = _ := by ring

variable {κ : Type} [Fintype κ] (b : OrthonormalBasis κ ℝ E)

/-- The mean value inequality with the normalized kernel. -/
theorem sub_mean : ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : E → E →L[ℝ] E) (w f : E → ℝ) (x : E) (τ : E →L[ℝ] E) (B δ t : ℝ),
    0 < t → 0 ≤ B → 0 ≤ δ → δ*t ≤ 1 → Continuous σ → Continuous w → Continuous f → 0 < w x →
    (∀ y, τ (σ x y) = y) → (∀ y, σ x (τ y) = y) → ‖σ x‖ ≤ 2 →
    (∀ z, ‖z-x‖ ≤ t → ‖τ.comp (σ z)-1‖ ≤ δ*‖z-x‖) → (∀ z, ‖z-x‖ ≤ t → |w z/w x-1| ≤ δ*‖z-x‖) →
    (∀ z, ‖z-x‖ ≤ t → |f z-f x| ≤ B*‖z-x‖) → (∀ a : ℝ, WeakSub μ b σ w (closedBall x t) fun _ => a) →
    WeakSub μ b σ w (closedBall x t) f → f x ≤ mean μ (ker μ τ) t f x+C*B*δ*t^2 := by
  obtain ⟨C, C0, w₀⟩ := weak_mean μ b
  refine ⟨C, C0, fun σ w f x τ B δ t t0 B0 δ0 δt cσ cw cf wx l₁ l₂ nσ hσ hw hf one sub => ?_⟩
  have a := w₀ σ w f x τ B δ t t0 B0 δ0 δt cσ cw cf wx l₁ l₂ nσ hσ hw hf (one 1) (one (-1)) sub
  have mp : 0 < ∫ y, bump (τ y) ∂μ := mass_pos μ l₁
  have e : mean μ (ker μ τ) t f x = (∫ y, bump (τ y) ∂μ)⁻¹*∫ y, f (x+t • y)*bump (τ y) ∂μ := by
    rw [mean, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => by simp only [ker]; ring)
  rw [e, ← sub_le_iff_le_add, inv_mul_eq_div, le_div_iff₀ mp]
  linarith

/-- The average of a nonnegative function is bounded by its integral over the ball. -/
theorem mean_ball : ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : E →L[ℝ] E), Near1 τ → ∀ (f : E → ℝ), Continuous f → (∀ y, 0 ≤ f y) →
    ∀ (x : E) (t : ℝ), 0 < t → mean μ (ker μ τ) t f x*μ.real (closedBall x t) ≤ C*∫ y in closedBall x t, f y ∂μ := by
  obtain ⟨m, m0, hm⟩ := mass_low (E := E) μ
  have cb := (bump_smooth (E := E)).continuous
  obtain ⟨S, hS⟩ := bump_compact.exists_bound_of_continuous (cb : Continuous (bump (E := E)))
  have S0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  let V := μ.real (closedBall (0 : E) 1)
  refine ⟨m⁻¹*S*V, by positivity, fun τ h f cf f0 x t t0 => ?_⟩
  let M := ∫ y, bump (τ y) ∂μ
  have M0 : 0 < M := m0.trans_le (hm τ h)
  let N := finrank ℝ E
  let g : E → ℝ := (closedBall x t).indicator f
  have ig : Integrable g μ :=
    (integrable_indicator_iff measurableSet_closedBall).mpr (cf.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have sc : ∫ y, g (x+t • y) ∂μ = (t^N)⁻¹*∫ y in closedBall x t, f y ∂μ := by
    rw [Measure.integral_comp_smul_of_nonneg μ (fun y => g (x+y)) t (hR := t0.le), integral_add_left_eq_self g x,
      integral_indicator measurableSet_closedBall, smul_eq_mul]
  have mem (y : E) : x+t • y ∈ closedBall x t ↔ ‖y‖ ≤ 1 := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t0.le, mul_le_iff_le_one_right t0]
  have igs : Integrable (fun y => g (x+t • y)) μ := by
    have : (fun y => g (x+t • y)) = (closedBall (0 : E) 1).indicator fun y => f (x+t • y) := funext fun y => by
      simp only [g, indicator, mem, mem_closedBall_zero_iff]
    rw [this]
    exact (integrable_indicator_iff measurableSet_closedBall).mpr
      ((cf.comp (by fun_prop)).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have ik : Integrable (fun y => f (x+t • y)*ker μ τ y) μ :=
    ((cf.comp (by fun_prop)).mul (continuous_const.mul (cb.comp τ.continuous))).integrable_of_hasCompactSupport
      ((bump_near1 h).mul_left.mul_left)
  have a : mean μ (ker μ τ) t f x ≤ m⁻¹*S*((t^N)⁻¹*∫ y in closedBall x t, f y ∂μ) := by
    rw [← sc, ← integral_const_mul]
    refine integral_mono ik (igs.const_mul _) fun y => ?_
    by_cases hy : ‖y‖ ≤ 1
    · have e : g (x+t • y) = f (x+t • y) := indicator_of_mem ((mem y).mpr hy) _
      simp only [e]
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (f0 _)
      exact mul_le_mul (inv_anti₀ m0 (hm τ h)) ((le_abs_self _).trans (hS _)) (bump_nonneg _) (by positivity)
    · have e : g (x+t • y) = 0 := indicator_of_notMem (fun h => hy ((mem y).mp h)) _
      simp only [e, ker, bump_zero (h.half (not_le.mp hy).le), mul_zero, le_refl]
  have v : μ.real (closedBall x t) = t^N*V := by
    simp only [V]
    rw [Measure.real, Measure.real, Measure.addHaar_closedBall μ x t0.le, Measure.addHaar_closedBall μ 0 zero_le_one,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    simp [N]
  rw [v]
  refine (mul_le_mul_of_nonneg_right a (by positivity)).trans_eq ?_
  field_simp

end HarmonicMaps
