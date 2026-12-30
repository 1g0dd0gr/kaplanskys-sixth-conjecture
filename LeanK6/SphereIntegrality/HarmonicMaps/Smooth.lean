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

public import LeanK6.SphereIntegrality.HarmonicMaps.Weak
public import LeanK6.SphereIntegrality.HarmonicMaps.Slab
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Harmonic functions on a flat space

The normalized kernels `ker`, the mean value inequality for the flat
Laplacian (`flat_mean`), smoothness (`weyl`), Liouville's theorem for
Lipschitz functions (`liouville`) and the function whose slope is attained at
a point (`harm_line`). -/
noncomputable section
namespace HarmonicMaps
open MeasureTheory Filter Topology Metric Set Module
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped RealInnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem bump_compact : HasCompactSupport (bump (E := E)) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) (1/2)) fun y hy => bump_zero (by
    rw [mem_closedBall_zero_iff, not_le] at hy; exact hy.le)

theorem bump_origin : bump (0 : E) = 0 := by
  have h : prof₁ 0 = 0 := by
    have : prof =ᶠ[𝓝[≤] 0] fun _ => 1 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs : s ≤ 0 := hs
      exact Real.smoothTransition.one_of_one_le (by linarith)
    have d := (prof_deriv 0).hasDerivWithinAt (s := Iic 0)
    have d' : HasDerivWithinAt prof 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (1 : ℝ)).congr_of_eventuallyEq this
        (Real.smoothTransition.one_of_one_le (by norm_num))
    exact (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ d d'
  rw [bump, norm_zero, zero_pow two_ne_zero, h, mul_zero]

/-- The normalized elliptic kernel. -/
def ker (τ : E →L[ℝ] E) (y : E) : ℝ := (∫ y, bump (τ y) ∂μ)⁻¹*bump (τ y)

theorem bump_shift : ∃ A : ℝ, 0 ≤ A ∧ ∀ h : E, ∫ y, |bump (y-h)-bump y| ∂μ ≤ A*‖h‖ := by
  obtain ⟨Λ, hΛ⟩ := (bump_smooth (E := E)).lipschitzWith_of_hasCompactSupport bump_compact (by simp)
  let V := μ.real (closedBall (0 : E) (1/2))
  refine ⟨2*V*Λ, by positivity, fun h => ?_⟩
  have fin (x : E) : μ (closedBall x (1/2)) ≠ ⊤ := measure_closedBall_lt_top.ne
  have i (x : E) : Integrable ((closedBall x (1/2)).indicator fun _ => Λ*‖h‖) μ :=
    (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (fin x))
  have cb := (bump_smooth (E := E)).continuous
  have sh : HasCompactSupport fun y : E => bump (y-h) := bump_compact.comp_homeomorph (Homeomorph.subRight h)
  have j : Integrable (fun y : E => |bump (y-h)-bump y|) μ :=
    (((cb.comp (by fun_prop)).integrable_of_hasCompactSupport sh).sub
      (cb.integrable_of_hasCompactSupport bump_compact)).abs
  refine (integral_mono j ((i 0).add (i h)) fun y => ?_).trans ?_
  · have l : |bump (y-h)-bump y| ≤ Λ*‖h‖ := by
      have := hΛ.dist_le_mul (y-h) y
      rwa [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg] at this
    have p (x : E) : 0 ≤ (closedBall x (1/2)).indicator (fun _ => Λ*‖h‖) y :=
      indicator_nonneg (fun _ _ => by positivity) _
    simp only [Pi.add_apply]
    by_cases h₀ : y ∈ closedBall (0 : E) (1/2)
    · have := p h
      rw [indicator_of_mem h₀]; linarith
    by_cases h₁ : y ∈ closedBall h (1/2)
    · have := p 0
      rw [indicator_of_mem h₁]; linarith
    · rw [mem_closedBall_zero_iff, not_le] at h₀
      rw [mem_closedBall_iff_norm, not_le] at h₁
      rw [bump_zero h₀.le, bump_zero h₁.le, sub_zero, abs_zero]
      exact add_nonneg (p 0) (p h)
  · rw [integral_add' (i 0) (i h), integral_indicator measurableSet_closedBall,
      integral_indicator measurableSet_closedBall, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      Measure.real, Measure.real, Measure.addHaar_closedBall_center μ h]
    exact le_of_eq (by simp only [V, Measure.real]; ring)

variable [Nontrivial E]

theorem bump_pos : 0 < ∫ y : E, bump y ∂μ := (bump_mass μ).resolve_right (not_subsingleton_iff_nontrivial.mpr ‹_›)

theorem det_unit {τ S : E →L[ℝ] E} (h : ∀ y, τ (S y) = y) : LinearMap.det τ.toLinearMap ≠ 0 := by
  have : LinearMap.det τ.toLinearMap*LinearMap.det S.toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have : τ.toLinearMap ∘ₗ S.toLinearMap = LinearMap.id := LinearMap.ext h
    rw [this, LinearMap.det_id]
  exact left_ne_zero_of_mul_eq_one this

theorem mass_pos {τ S : E →L[ℝ] E} (h : ∀ y, τ (S y) = y) : 0 < ∫ y, bump (τ y) ∂μ := by
  rw [integral_linear μ τ (det_unit h) bump]
  exact mul_pos (abs_pos.mpr (inv_ne_zero (det_unit h))) (bump_pos μ)

/-- The normalized kernels are averaging kernels, with a common constant. -/
theorem ker_kernel : ∃ L : ℝ, 0 ≤ L ∧ ∀ τ S : E →L[ℝ] E, (∀ y, τ (S y) = y) → (∀ y, S (τ y) = y) → ‖S‖ ≤ 2 →
    ‖τ‖ ≤ 2 → Kernel μ L (ker μ τ) := by
  obtain ⟨A, A0, hA⟩ := bump_shift (E := E) μ
  have m0 := bump_pos (E := E) μ
  refine ⟨(∫ y : E, bump y ∂μ)⁻¹*(A*2), by positivity, fun τ S h₁ h₂ nS nτ => ?_⟩
  have mp := mass_pos μ h₁
  refine ⟨continuous_const.mul (bump_smooth.continuous.comp τ.continuous),
    fun y => mul_nonneg (inv_nonneg.mpr mp.le) (bump_nonneg _), fun y hy => ?_, ?_, fun h => ?_⟩
  · have h : ‖y‖ ≤ 2*‖τ y‖ := by
      calc ‖y‖ = ‖S (τ y)‖ := by rw [h₂]
        _ ≤ ‖S‖*‖τ y‖ := S.le_opNorm _
        _ ≤ _ := mul_le_mul_of_nonneg_right nS (norm_nonneg _)
    rw [ker, bump_zero (by linarith), mul_zero]
  · simp only [ker]
    rw [integral_const_mul, inv_mul_cancel₀ mp.ne']
  · have J0 : 0 < |(LinearMap.det τ.toLinearMap)⁻¹| := abs_pos.mpr (inv_ne_zero (det_unit h₁))
    have e (y : E) : |ker μ τ (y-h)-ker μ τ y| = (∫ y, bump (τ y) ∂μ)⁻¹*|bump (τ y-τ h)-bump (τ y)| := by
      rw [ker, ker, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr mp), map_sub]
    simp only [e]
    rw [integral_const_mul, integral_linear μ τ (det_unit h₁) fun y => |bump (y-τ h)-bump y|,
      integral_linear μ τ (det_unit h₁) bump, mul_inv, mul_mul_mul_comm, mul_comm _⁻¹ |_|, mul_inv_cancel₀ J0.ne', one_mul,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hA _).trans ?_) (inv_nonneg.mpr m0.le)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (τ.le_of_opNorm_le nτ h) A0

variable {κ : Type} [Fintype κ] (b : OrthonormalBasis κ ℝ E)

theorem one_id (v : E) : (1 : E →L[ℝ] E) v = v := rfl

/-- Weakly subharmonic for the flat Laplacian. -/
def WSub (U : Set E) (f : E → ℝ) : Prop := WeakSub μ b (fun _ => 1) (fun _ => 1) U f

theorem WSub.mono {U V : Set E} {f : E → ℝ} (h : WSub μ b V f) (UV : U ⊆ V) : WSub μ b U f :=
  fun ψ s c t p => h ψ s c (t.trans UV) p

theorem flat_zero {ψ : E → ℝ} (s : ContDiff ℝ ∞ ψ) (c : HasCompactSupport ψ) (v : E) :
    ∫ z, hess ψ z v v ∂μ = 0 := by
  have s₁ : ContDiff ℝ ∞ (fun z => fderiv ℝ ψ z v) := (s.fderiv_right (by simp)).clm_apply contDiff_const
  have c₁ : HasCompactSupport (fun z => fderiv ℝ ψ z v) := (c.fderiv ℝ).comp_left (g := fun l : E →L[ℝ] ℝ => l v) rfl
  have e (z : E) : hess ψ z v v = fderiv ℝ (fun z => fderiv ℝ ψ z v) z v := by
    have d := ((s.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
    have := (((ContinuousLinearMap.apply ℝ ℝ) v).hasFDerivAt.comp z d).fderiv
    have h : (⇑((ContinuousLinearMap.apply ℝ ℝ) v) ∘ fderiv ℝ ψ) = fun z => fderiv ℝ ψ z v := rfl
    rw [h] at this
    rw [this]; rfl
  simp only [e]
  have i₁ : Integrable (fun z => fderiv ℝ (fun z => fderiv ℝ ψ z v) z v) μ :=
    ((s₁.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((c₁.fderiv ℝ).comp_left (g := fun l : E →L[ℝ] ℝ => l v) rfl)
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := fun _ : E => (1 : ℝ))
    (g := fun z => fderiv ℝ ψ z v) (v := v) (by simp) (by simpa using i₁)
    (by simpa using s₁.continuous.integrable_of_hasCompactSupport c₁) (fun _ _ => differentiableAt_const _)
    (fun x _ => s₁.differentiable (by simp) x)
  simpa using this

theorem flat_const (U : Set E) (a : ℝ) : WSub μ b U fun _ => a := fun ψ s c _ _ => by
  have i (k : κ) : Integrable (fun z => hess ψ z (b k) (b k)) μ := by
    have h := (s.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
    exact ((h.clm_apply continuous_const).clm_apply continuous_const).integrable_of_hasCompactSupport
      (((c.fderiv ℝ).fderiv ℝ).comp_left (g := fun l : E →L[ℝ] E →L[ℝ] ℝ => l (b k) (b k)) rfl)
  simp only [one_id, mul_one]
  rw [integral_const_mul, integral_finsetSum _ fun k _ => i k]
  simp [flat_zero μ s c]

theorem one_kernel : ∃ L : ℝ, 0 ≤ L ∧ Kernel μ L (ker μ 1) := by
  obtain ⟨L, L0, h⟩ := ker_kernel (E := E) μ
  have : ‖(1 : E →L[ℝ] E)‖ ≤ 2 := by simp
  exact ⟨L, L0, h 1 1 (fun _ => rfl) (fun _ => rfl) this this⟩

theorem flat_mean {f : E → ℝ} (cf : Continuous f) {x : E} {t B : ℝ} (t0 : 0 < t) (B0 : 0 ≤ B)
    (hf : ∀ z, ‖z-x‖ ≤ t → |f z-f x| ≤ B*‖z-x‖) (h : WSub μ b (closedBall x t) f) :
    f x ≤ mean μ (ker μ 1) t f x := by
  obtain ⟨C, C0, w⟩ := weak_mean μ b
  have := w (fun _ => 1) (fun _ => 1) f x 1 B 0 t t0 B0 le_rfl (by simp) continuous_const continuous_const cf one_pos
    (fun _ => rfl) (fun _ => rfl) (by simp) (fun z _ => by simp [← ContinuousLinearMap.mul_def]) (by simp) hf
    (flat_const μ b _ 1) (flat_const μ b _ (-1)) h
  have mp : 0 < ∫ y, bump ((1 : E →L[ℝ] E) y) ∂μ := mass_pos μ (S := 1) fun _ => rfl
  have e : mean μ (ker μ 1) t f x = (∫ y, bump ((1 : E →L[ℝ] E) y) ∂μ)⁻¹*∫ y, f (x+t • y)*bump ((1 : E →L[ℝ] E) y) ∂μ := by
    rw [mean, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => by simp only [ker]; ring)
  rw [e, inv_mul_eq_div, le_div_iff₀ mp]
  simpa using this

theorem lip_near {f : E → ℝ} {B : ℝ} (hf : ∀ z z', |f z-f z'| ≤ B*‖z-z'‖) : Continuous f := by
  have B' (z z' : E) : dist (f z) (f z') ≤ Real.toNNReal B*dist z z' := by
    rw [Real.dist_eq, dist_eq_norm]
    exact (hf z z').trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal B) (norm_nonneg _))
  exact (LipschitzWith.of_dist_le_mul B').continuous

/-- The mean value equation of a Lipschitz harmonic function. -/
theorem flat_eq {f : E → ℝ} {x : E} {t B : ℝ} (t0 : 0 < t) (B0 : 0 ≤ B) (hf : ∀ z z', |f z-f z'| ≤ B*‖z-z'‖)
    (h : WSub μ b (closedBall x t) f) (h' : WSub μ b (closedBall x t) fun z => -f z) :
    mean μ (ker μ 1) t f x = f x := by
  have cf := lip_near hf
  have a := flat_mean μ b cf t0 B0 (fun z _ => hf z x) h
  have a' := flat_mean μ b (f := fun z => -f z) cf.neg t0 B0 (fun z _ => by
    have := hf x z
    rw [norm_sub_rev] at this
    rwa [show -f z- -f x = f x-f z by ring]) h'
  have e : mean μ (ker μ 1) t (fun z => -f z) x = -mean μ (ker μ 1) t f x := by
    simp only [mean, neg_mul, integral_neg]
  rw [e] at a'
  linarith

/-- Lipschitz harmonic functions are smooth. -/
theorem weyl {f : E → ℝ} {B : ℝ} (B0 : 0 ≤ B) (hf : ∀ z z', |f z-f z'| ≤ B*‖z-z'‖) {U : Set E} (oU : IsOpen U)
    (h : WSub μ b U f) (h' : WSub μ b U fun z => -f z) : ContDiffOn ℝ ∞ f U := by
  intro x₀ hx₀
  obtain ⟨R, R0, hR⟩ := Metric.isOpen_iff.mp oU x₀ hx₀
  let r := R/3
  have r0 : 0 < r := by positivity
  let N := finrank ℝ E
  let g (u : E) : ℝ := (r^N)⁻¹*ker μ 1 (-(r⁻¹ • u))
  have sg : ContDiff ℝ ∞ g := by
    refine contDiff_const.mul (contDiff_const.mul (bump_smooth.comp ?_))
    exact (ContinuousLinearMap.contDiff _).comp (contDiff_const_smul _).neg
  have cg : HasCompactSupport g := HasCompactSupport.intro (isCompact_closedBall (0 : E) r) fun u hu => by
    rw [mem_closedBall_zero_iff, not_le] at hu
    have : 1/2 ≤ ‖(1 : E →L[ℝ] E) (-(r⁻¹ • u))‖ := by
      rw [one_id, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg r0.le, inv_mul_eq_div,
        le_div_iff₀ r0]
      linarith
    simp only [g, ker, bump_zero this, mul_zero]
  have cf := lip_near hf
  have s := cg.contDiff_convolution_right (n := ⊤) (ContinuousLinearMap.mul ℝ ℝ) (cf.locallyIntegrable (μ := μ)) sg
  refine (s.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [ball_mem_nhds x₀ r0] with x hx
  have sub : closedBall x r ⊆ U := (closedBall_subset_ball' (by
    rw [mem_ball] at hx
    have : R = 3*r := by simp only [r]; ring
    linarith)).trans hR
  have m := flat_eq μ b r0 B0 hf (h.mono μ b sub) (h'.mono μ b sub)
  rw [← m, mean, MeasureTheory.convolution_def,
    ← integral_add_left_eq_self (fun t => ContinuousLinearMap.mul ℝ ℝ (f t) (g (x-t))) x]
  have := Measure.integral_comp_smul_of_nonneg μ (fun z => f (x+z)*g (-z)) r (hR := r0.le)
  have e (y : E) : f (x+r • y)*g (-(r • y)) = (r^N)⁻¹*(f (x+r • y)*ker μ 1 y) := by
    simp only [g, smul_neg, neg_neg, inv_smul_smul₀ r0.ne']; ring
  simp only [e] at this
  rw [integral_const_mul, smul_eq_mul] at this
  rw [mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ r0.ne')) this]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [ContinuousLinearMap.mul_apply', sub_add_cancel_left]

/-- Lipschitz harmonic functions on the whole space are affine. -/
theorem liouville {f : E → ℝ} {B : ℝ} (B0 : 0 ≤ B) (hf : ∀ z z', |f z-f z'| ≤ B*‖z-z'‖)
    (h : WSub μ b univ f) (h' : WSub μ b univ fun z => -f z) : ∃ A : E →L[ℝ] ℝ, ∀ x, f x = f 0+A x := by
  have cf := lip_near hf
  obtain ⟨L, L0, k⟩ := one_kernel (E := E) μ
  have m (x : E) {t : ℝ} (t0 : 0 < t) : mean μ (ker μ 1) t f x = f x :=
    flat_eq μ b t0 B0 hf (h.mono μ b (subset_univ _)) (h'.mono μ b (subset_univ _))
  have key (x y : E) : f (x+y)-f x = f y-f 0 := by
    let g (z : E) : ℝ := f (z+y)-f z
    have c₁ : Continuous fun z => f (z+y) := by fun_prop
    have cg : Continuous g := c₁.sub cf
    have mg (z : E) {t : ℝ} (t0 : 0 < t) : mean μ (ker μ 1) t g z = g z := by
      rw [k.mean_sub c₁ cf, m z t0]
      have : mean μ (ker μ 1) t (fun z => f (z+y)) z = mean μ (ker μ 1) t f (z+y) := by
        simp only [mean]
        exact integral_congr_ae (.of_forall fun w => by simp only [add_right_comm])
      rw [this, m _ t0]
    have bd (z : E) : |g z| ≤ B*‖y‖ := by
      have := hf (z+y) z
      rwa [add_sub_cancel_left] at this
    have st (t : ℝ) (t0 : 0 < t) : |g x-g 0| ≤ B*‖y‖*L*‖x‖*t⁻¹ := by
      have := k.mean_shift cg (x := 0) (h := x) t0 (by positivity : 0 ≤ B*‖y‖) fun z _ => bd z
      rw [zero_add, mg _ t0, mg _ t0] at this
      exact this.trans_eq (by ring)
    have lim : Tendsto (fun t : ℝ => B*‖y‖*L*‖x‖*t⁻¹) atTop (𝓝 (B*‖y‖*L*‖x‖*0)) := tendsto_inv_atTop_zero.const_mul _
    rw [mul_zero] at lim
    have := ge_of_tendsto lim ((eventually_gt_atTop 0).mono st)
    have := abs_nonpos_iff.mp this
    simp only [g, zero_add] at this
    linarith
  let A₀ : E →+ ℝ := ⟨⟨fun x => f x-f 0, by simp⟩, fun x y => by simp only; linarith [key x y]⟩
  exact ⟨A₀.toRealLinearMap (cf.sub continuous_const), fun x => by
    have : A₀.toRealLinearMap (cf.sub continuous_const) x = f x-f 0 := rfl
    rw [this]; ring⟩

/-- A harmonic function whose largest slope is attained at a point is affine along a short segment. -/
theorem harm_line {f : E → ℝ} {A B : ℝ} (A0 : 0 ≤ A) (hA : ∀ z z', |f z-f z'| ≤ A*‖z-z'‖) (B0 : 0 ≤ B) {y e : E} {R : ℝ}
    (R0 : 0 < R) (hf : ∀ z ∈ ball y R, ∀ z' ∈ ball y R, |f z-f z'| ≤ B*‖z-z'‖)
    (h : WSub μ b (ball y R) f) (h' : WSub μ b (ball y R) fun z => -f z) (ne : ‖e‖ = 1) (he : fderiv ℝ f y e = B) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Icc 0 r, f (y+s • e)-f y = B*s := by
  have cf := lip_near hA
  have s := weyl μ b A0 hA isOpen_ball h h'
  have df {z : E} (hz : z ∈ ball y R) : HasFDerivAt f (fderiv ℝ f z) z :=
    ((s.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hz)).hasFDerivAt
  have cd : ContinuousOn (fderiv ℝ f) (ball y R) := s.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have le {z : E} (hz : z ∈ ball y R) : fderiv ℝ f z e ≤ B := by
    have : ‖fderiv ℝ f z‖ ≤ B := norm_fderiv_le_of_lip' ℝ B0 (by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hf w hw z hz)
    have := (fderiv ℝ f z).le_of_opNorm_le this e
    rw [ne, mul_one] at this
    exact (le_abs_self _).trans this
  obtain ⟨L, L0, k₀⟩ := one_kernel (E := E) μ
  let ρ := ker μ (1 : E →L[ℝ] E)
  have k : Kernel μ L ρ := k₀
  -- the slope has the mean value property at the point
  have slope {t : ℝ} (t0 : 0 < t) (tR : t < R/2) : ∀ w, ρ w ≠ 0 → fderiv ℝ f (y+t • w) e = B := by
    have inb {q : ℝ} (hq : q ∈ ball (0 : ℝ) (R/2)) {w : E} (hw : ‖w‖ ≤ 1) : y+q • e+t • w ∈ ball y R := by
      rw [mem_ball_iff_norm, add_assoc, add_sub_cancel_left]
      rw [mem_ball_zero_iff] at hq
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, ne, mul_one, Real.norm_of_nonneg t0.le]
      have := mul_le_mul_of_nonneg_left hw t0.le
      linarith
    let F (q : ℝ) (w : E) : ℝ := f (y+q • e+t • w)*ρ w
    let F' (q : ℝ) (w : E) : ℝ := fderiv ℝ f (y+q • e+t • w) e*ρ w
    have cs (g : E → ℝ) : (fun w => g w*ρ w) = fun w => (closedBall (0 : E) 1).indicator (fun w => g w*ρ w) w := by
      funext w
      by_cases hw : w ∈ closedBall (0 : E) 1
      · rw [indicator_of_mem hw]
      · rw [indicator_of_notMem hw, show ρ w = 0 from k.supp w (by simpa using hw), mul_zero]
    have mF' : AEStronglyMeasurable (F' 0) μ := by
      simp only [F']
      rw [cs fun w => fderiv ℝ f (y+(0 : ℝ) • e+t • w) e]
      refine (aestronglyMeasurable_indicator_iff measurableSet_closedBall).mpr ?_
      refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ k.cont.continuousOn) measurableSet_closedBall
      refine ContinuousOn.clm_apply (cd.comp (by fun_prop) fun w hw => ?_) continuousOn_const
      exact inb (mem_ball_self (by positivity)) (by simpa using hw)
    have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F') (x₀ := (0 : ℝ))
      (s := ball (0 : ℝ) (R/2)) (bound := fun w => A*ρ w) (ball_mem_nhds _ (by positivity))
      (.of_forall fun q => (k.integrable cf (y+q • e) t).aestronglyMeasurable) (k.integrable cf (y+(0 : ℝ) • e) t) mF'
      (.of_forall fun w q hq => ?_) ((k.cont.integrable_of_hasCompactSupport k.compact).const_mul A)
      (.of_forall fun w q hq => ?_))
    rotate_left
    · simp only [F', norm_mul, Real.norm_of_nonneg (k.nonneg w)]
      refine mul_le_mul_of_nonneg_right ?_ (k.nonneg w)
      have : ‖fderiv ℝ f (y+q • e+t • w)‖ ≤ A := norm_fderiv_le_of_lip' ℝ A0 (.of_forall fun w => hA w _)
      have := (fderiv ℝ f (y+q • e+t • w)).le_of_opNorm_le this e
      rwa [ne, mul_one] at this
    · by_cases hw : ‖w‖ ≤ 1
      · have a : HasDerivAt (fun q : ℝ => y+q • e+t • w) e q := by
          simpa using (((hasDerivAt_id q).smul_const e).const_add y).add_const (t • w)
        exact ((df (inb hq hw)).comp_hasDerivAt q a).mul_const _
      · simp only [F, F', k.supp w (not_le.mp hw), mul_zero]
        exact hasDerivAt_const _ _
    obtain ⟨iF', d⟩ := d
    have e₁ : (fun q : ℝ => ∫ w, F q w ∂μ) =ᶠ[𝓝 0] fun q => f (y+q • e) := by
      filter_upwards [ball_mem_nhds (0 : ℝ) (by positivity : 0 < R/2)] with q hq
      have sub : closedBall (y+q • e) t ⊆ ball y R := closedBall_subset_ball' (by
        rw [mem_ball_zero_iff] at hq
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, ne, mul_one]
        linarith)
      exact flat_eq μ b t0 A0 hA (h.mono μ b sub) (h'.mono μ b sub)
    have d₂ : HasDerivAt (fun q : ℝ => f (y+q • e)) (fderiv ℝ f y e) 0 := by
      have a : HasDerivAt (fun q : ℝ => y+q • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
      have := df (z := y+(0 : ℝ) • e) (by simpa using R0)
      rw [zero_smul, add_zero] at this
      exact HasFDerivAt.comp_hasDerivAt (l := f) (0 : ℝ) (by rwa [zero_smul, add_zero]) a
    have v := (d.congr_of_eventuallyEq e₁.symm).unique d₂
    rw [he] at v
    -- the nonnegative defect has integral zero
    have iρ := k.cont.integrable_of_hasCompactSupport (μ := μ) k.compact
    have z : ∫ w, (B*ρ w-F' 0 w) ∂μ = 0 := by
      rw [integral_sub (iρ.const_mul B) iF', v, integral_const_mul, k.one]; ring
    have ae := (integral_eq_zero_iff_of_nonneg (fun w => by
      simp only [F', Pi.zero_apply, Pi.sub_apply]
      by_cases hw : ‖w‖ ≤ 1
      · have := mul_le_mul_of_nonneg_right (le (inb (mem_ball_self (by positivity)) hw)) (k.nonneg w)
        linarith
      · rw [k.supp w (not_le.mp hw), mul_zero, mul_zero, sub_zero]) ((iρ.const_mul B).sub iF')).mp z
    have dense := Measure.dense_of_ae ae
    intro w hw
    have w1 : ‖w‖ ≤ 1 := by
      by_contra no
      exact hw (k.supp w (not_le.mp no))
    have wb : y+(0 : ℝ) • e+t • w ∈ ball y R := inb (mem_ball_self (by positivity)) w1
    have ca : ContinuousAt (fun w => B*ρ w-F' 0 w) w := by
      refine (continuousAt_const.mul k.cont.continuousAt).sub (ContinuousAt.mul ?_ k.cont.continuousAt)
      refine ContinuousAt.clm_apply ?_ continuousAt_const
      exact (cd.continuousAt (isOpen_ball.mem_nhds wb)).comp (f := fun w => y+(0 : ℝ) • e+t • w) (by fun_prop)
    have val : B*ρ w-F' 0 w = 0 := by
      by_contra no
      obtain ⟨w', hw', h₀⟩ := (mem_closure_iff_nhds.mp (dense w)) _ (ca.eventually_ne no)
      exact hw' h₀
    simp only [F', zero_smul, add_zero] at val
    exact mul_right_cancel₀ hw (by linarith)
  -- a sphere on which the kernel is positive
  obtain ⟨w₀, hw₀⟩ : ∃ w, ρ w ≠ 0 := by
    by_contra! no
    have := k.one
    simp only [no, integral_zero, zero_ne_one] at this
  have c0 : 0 < ‖w₀‖ := norm_pos_iff.mpr fun h0 => hw₀ (by
    simp only [ρ, ker, h0, map_zero, bump_origin, mul_zero])
  have hc : ρ (‖w₀‖ • e) ≠ 0 := by
    have : ρ (‖w₀‖ • e) = ρ w₀ := by
      simp only [ρ, ker, bump, one_id, norm_smul, norm_norm, ne, mul_one]
    rwa [this]
  let r := min (‖w₀‖*(R/4)) (R/2)
  have r0 : 0 < r := lt_min (by positivity) (by positivity)
  refine ⟨r, r0, fun q hq => ?_⟩
  have on {q : ℝ} (hq : q ∈ Icc 0 r) : y+q • e ∈ ball y R := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, ne, mul_one, Real.norm_of_nonneg hq.1]
    have := hq.2.trans (min_le_right _ _)
    linarith
  have dq {q : ℝ} (hq : q ∈ Icc 0 r) : HasDerivAt (fun q : ℝ => f (y+q • e)-B*q) (fderiv ℝ f (y+q • e) e-B) q := by
    have a : HasDerivAt (fun q : ℝ => y+q • e) e q := by simpa using ((hasDerivAt_id q).smul_const e).const_add y
    exact ((df (on hq)).comp_hasDerivAt q a).sub (by simpa using (hasDerivAt_id q).const_mul B)
  have := constant_of_has_deriv_right_zero (a := 0) (b := r) (f := fun q : ℝ => f (y+q • e)-B*q)
    (fun q hq => (dq hq).continuousAt.continuousWithinAt) (fun q hq => by
      have z : fderiv ℝ f (y+q • e) e-B = 0 := by
        rcases hq.1.eq_or_lt with h0 | h0
        · rw [← h0, zero_smul, add_zero, he, sub_self]
        · have := slope (t := q/‖w₀‖) (by positivity) (by
            rw [div_lt_iff₀ c0]
            have := hq.2.trans_le (min_le_left _ _)
            nlinarith) _ hc
          rw [smul_smul, div_mul_cancel₀ _ c0.ne'] at this
          rw [this, sub_self]
      have := (dq ⟨hq.1, hq.2.le⟩).hasDerivWithinAt (s := Ici q)
      rwa [z] at this) q hq
  simp only [zero_smul, add_zero, mul_zero, sub_zero] at this
  linarith

end HarmonicMaps
