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

public import LeanK6.SphereIntegrality.HarmonicMaps.Thin
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Bounded holomorphic functions extend across thin sets

The power sums are bounded and holomorphic on the regular set. The smooth cutoffs give
the weak Cauchy–Riemann equation, and a radial mollification is the extension.
-/
noncomputable section
namespace HarmonicMaps
open MeasureTheory Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff NNReal Convolution Real

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℂ E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The `(0,1)`-part of the derivative of a test function. -/
def dbar (τ : E → ℝ) (z w : E) : ℂ := (fderiv ℝ τ z w : ℂ)+Complex.I*(fderiv ℝ τ z (Complex.I • w) : ℂ)

theorem norm_dbar_le (τ : E → ℝ) (z w : E) : ‖dbar τ z w‖ ≤ 2*‖w‖*‖fderiv ℝ τ z‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
  have a := (fderiv ℝ τ z).le_opNorm w
  have b := (fderiv ℝ τ z).le_opNorm (Complex.I • w)
  rw [norm_turn] at b
  linarith

theorem dbar_continuous {τ : E → ℝ} (sτ : ContDiff ℝ ∞ τ) (w : E) : Continuous fun z => dbar τ z w := by
  have a := (deriv_smooth sτ w).continuous
  have b := (deriv_smooth sτ (Complex.I • w)).continuous
  unfold dbar; fun_prop

/-- The integral of a derivative of a function with compact support. -/
theorem integral_deriv_zero {h : E → F} (dh : Differentiable ℝ h) (ch : HasCompactSupport h) (e : E)
    (ih : Integrable (fun z => fderiv ℝ h z e) μ) : ∫ z, fderiv ℝ h z e ∂μ = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨R, hR⟩ := ch.isCompact.isBounded.subset_ball 0
  let ψ : ContDiffBump (0 : E) := ⟨max R 1, max R 1+1, by positivity, by linarith⟩
  have one {z : E} (hz : z ∈ tsupport h) : ψ =ᶠ[𝓝 z] 1 := by
    have : z ∈ ball (0 : E) (max R 1) := ball_subset_ball (le_max_left _ _) (hR hz)
    filter_upwards [isOpen_ball.mem_nhds this] with y hy
    exact ψ.one_of_mem_closedBall (ball_subset_closedBall hy)
  have dψ (z : E) : HasFDerivAt ψ (fderiv ℝ ψ z) z :=
    ((ψ.contDiff (n := 1)).differentiable one_ne_zero z).hasFDerivAt
  have off {z : E} : fderiv ℝ ψ z e • h z = 0 := by
    by_cases hz : z ∈ tsupport h
    · rw [(one hz).fderiv_eq]
      have : fderiv ℝ (1 : E → ℝ) z = 0 := fderiv_const_apply _
      rw [this, _root_.zero_apply, zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport hz, smul_zero]
  have same (z : E) : ψ z • fderiv ℝ h z e = fderiv ℝ h z e := by
    by_cases hz : z ∈ tsupport h
    · rw [(one hz).self_of_nhds, Pi.one_apply, one_smul]
    · rw [show fderiv ℝ h z = 0 from image_eq_zero_of_notMem_tsupport fun m => hz (tsupport_fderiv_subset ℝ m)]
      simp
  have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := μ) (f := ψ) (g := h)
    (f' := fun z => fderiv ℝ ψ z e) (g' := fun z => fderiv ℝ h z e) (v := e) (B := lsmul ℝ ℝ)
    (by simp only [lsmul_apply, off]; exact integrable_zero _ _ _)
    (by simpa only [lsmul_apply, same] using ih)
    (by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · have := dh.continuous
        have := ψ.continuous
        simp only [lsmul_apply]; fun_prop
      · exact ch.smul_left)
    (fun z _ => (dψ z).hasLineDerivAt e) (fun z _ => (dh z).hasFDerivAt.hasLineDerivAt e)
  simp only [lsmul_apply, off, same, integral_zero, neg_zero] at this
  exact this

/-- The weak Cauchy–Riemann equation across a thin set. -/
theorem weak_dbar {O K S : Set E} {f : E → F} {B : ℝ} (OK : O = interior K \ S)
    (cK : IsCompact K) (thin : Thin μ S K) (cf : ∀ z ∈ O, ContDiffAt ℂ 1 f z)
    (B0 : 0 ≤ B) (bf : ∀ z, ‖f z‖ ≤ B) (int : Integrable f μ)
    {τ : E → ℝ} (sτ : ContDiff ℝ ∞ τ) (cτ : HasCompactSupport τ) (sub : tsupport τ ⊆ interior K) (w : E) :
    ∫ z, dbar τ z w • f z ∂μ = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have df : ∀ z ∈ O, DifferentiableAt ℂ f z := fun z hz => (cf z hz).differentiableAt one_ne_zero
  obtain ⟨B₁, h₁⟩ := sτ.continuous.bounded_above_of_compact_support cτ
  obtain ⟨B₂, h₂⟩ := (sτ.continuous_fderiv (by simp)).bounded_above_of_compact_support (cτ.fderiv ℝ)
  let A := max 0 (max B₁ B₂)
  have A0 : 0 ≤ A := le_max_left _ _
  have a₁ (z) : ‖τ z‖ ≤ A := (h₁ z).trans ((le_max_left _ _).trans (le_max_right _ _))
  have a₂ (z) : ‖fderiv ℝ τ z‖ ≤ A := (h₂ z).trans ((le_max_right _ _).trans (le_max_right _ _))
  have bounded {g : E → ℂ} (cg : Continuous g) (sg : HasCompactSupport g) : Integrable (fun z => g z • f z) μ := by
    obtain ⟨c, hc⟩ := cg.bounded_above_of_compact_support sg
    exact int.bdd_smul c cg.aestronglyMeasurable (Eventually.of_forall hc)
  have sd {σ : E → ℝ} (cσ : HasCompactSupport σ) : HasCompactSupport fun z => dbar σ z w := by
    refine (cσ.fderiv ℝ).mono fun z hz => ?_
    contrapose hz
    rw [Function.notMem_support] at hz ⊢
    simp [dbar, hz]
  rw [← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun η η0 => ?_) (norm_nonneg _)
  rw [zero_add]
  let M := 2*‖w‖*A*B
  have M0 : 0 ≤ M := by positivity
  obtain ⟨χ, sχ, h01, offχ, i₁, i₂⟩ := thin (η/(2*(M+1))) (by positivity)
  have cχ := sχ.continuous
  have cχ' : Continuous (fderiv ℝ χ) := sχ.continuous_fderiv (by simp)
  let φ : E → ℝ := fun z => χ z*τ z
  have sφ : ContDiff ℝ ∞ φ := sχ.mul sτ
  have cφ : HasCompactSupport φ := cτ.mul_left
  have inO {z : E} (hz : z ∈ tsupport φ) : z ∈ O := by
    have zK := sub (tsupport_mul_subset_right hz)
    rw [OK]
    refine ⟨zK, fun zS => ?_⟩
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hz
    filter_upwards [offχ z ⟨zS, interior_subset zK⟩] with y hy
    simp only [φ, hy, zero_mul, Pi.zero_apply]
  let h : E → F := fun z => (φ z : ℂ) • f z
  have near0 {z : E} (hz : z ∉ tsupport φ) : h =ᶠ[𝓝 z] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
    simp only [h, hy, Pi.zero_apply, Complex.ofReal_zero, zero_smul]
  have dφ (z) : HasFDerivAt (fun y => (φ y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z ((sφ.differentiable (by simp)) z).hasFDerivAt
  have dh₁ {z : E} (hz : z ∈ O) (e : E) : HasFDerivAt h ((φ z : ℂ) • (fderiv ℂ f z).restrictScalars ℝ+
      (Complex.ofRealCLM.comp (fderiv ℝ φ z)).smulRight (f z)) z :=
    (dφ z).smul ((df z hz).hasFDerivAt.restrictScalars ℝ)
  have dh : Differentiable ℝ h := fun z => by
    by_cases hz : z ∈ tsupport φ
    · exact (dh₁ (inO hz) 0).differentiableAt
    · exact (near0 hz).differentiableAt_iff.mpr (differentiableAt_const _)
  have ch : HasCompactSupport h := by
    refine cφ.mono fun z hz => ?_
    contrapose hz
    rw [Function.notMem_support] at hz ⊢
    simp only [h, hz, Complex.ofReal_zero, zero_smul]
  -- the derivative of `h` in the two directions
  have key (z : E) : fderiv ℝ h z w+Complex.I • fderiv ℝ h z (Complex.I • w) = dbar φ z w • f z := by
    by_cases hz : z ∈ tsupport φ
    · rw [(dh₁ (inO hz) 0).fderiv]
      have c : fderiv ℂ f z (Complex.I • w) = Complex.I • fderiv ℂ f z w := map_smul _ _ _
      change (φ z : ℂ) • fderiv ℂ f z w+(fderiv ℝ φ z w : ℂ) • f z+Complex.I •
        ((φ z : ℂ) • fderiv ℂ f z (Complex.I • w)+(fderiv ℝ φ z (Complex.I • w) : ℂ) • f z) = _
      simp only [c, dbar, add_smul, smul_add, mul_smul]
      rw [smul_comm Complex.I (φ z : ℂ) (Complex.I • fderiv ℂ f z w), smul_smul Complex.I Complex.I,
        Complex.I_mul_I, neg_one_smul, smul_neg]
      abel
    · have a : fderiv ℝ h z = 0 := by rw [(near0 hz).fderiv_eq]; exact fderiv_const_apply _
      have b : fderiv ℝ φ z = 0 := image_eq_zero_of_notMem_tsupport fun m => hz (tsupport_fderiv_subset ℝ m)
      simp [a, b, dbar]
  have ihd (e : E) : Integrable (fun z => fderiv ℝ h z e) μ := by
    have sh : ContDiff ℝ 1 h := contDiff_iff_contDiffAt.mpr fun z => by
      by_cases hz : z ∈ tsupport φ
      · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (sφ.contDiffAt.of_le (by norm_cast))).smul
          ((cf z (inO hz)).restrict_scalars ℝ)
      · exact contDiffAt_const.congr_of_eventuallyEq (near0 hz)
    refine Continuous.integrable_of_hasCompactSupport ?_ ((ch.fderiv ℝ).comp_left (g := fun T : E →L[ℝ] F => T e)
      (_root_.zero_apply e))
    exact (sh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have zero : ∫ z, dbar φ z w • f z ∂μ = 0 := by
    have i₂ : Integrable (fun z => Complex.I • fderiv ℝ h z (Complex.I • w)) μ := (ihd _).smul _
    rw [← integral_congr_ae (Eventually.of_forall key), integral_add (ihd w) i₂, integral_smul,
      integral_deriv_zero μ dh ch w (ihd w), integral_deriv_zero μ dh ch _ (ihd _), smul_zero, add_zero]
  have it := bounded (dbar_continuous sτ w) (sd cτ)
  have ip := bounded (dbar_continuous sφ w) (sd cφ)
  have e : ∫ z, dbar τ z w • f z ∂μ = ∫ z, (dbar τ z w • f z-dbar φ z w • f z) ∂μ := by
    rw [integral_sub it ip, zero, sub_zero]
  rw [e]
  let G : E → ℝ := fun z => M*((1-χ z)+‖fderiv ℝ χ z‖)
  have iG : IntegrableOn G K μ := ContinuousOn.integrableOn_compact cK (by fun_prop)
  have eG : ∫ z, K.indicator G z ∂μ ≤ η := by
    rw [integral_indicator cK.measurableSet, integral_const_mul, integral_add
      (ContinuousOn.integrableOn_compact cK (by fun_prop)) (ContinuousOn.integrableOn_compact cK (by fun_prop))]
    calc _ ≤ M*(2*(η/(2*(M+1)))) := mul_le_mul_of_nonneg_left (by linarith) M0
      _ = η*(M/(M+1)) := by field_simp
      _ ≤ η*1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) η0.le
      _ = η := mul_one η
  refine (norm_integral_le_of_norm_le ((integrable_indicator_iff cK.measurableSet).mpr iG)
    (Eventually.of_forall fun z => ?_)).trans eG
  have dv (e : E) : fderiv ℝ φ z e = χ z*fderiv ℝ τ z e+τ z*fderiv ℝ χ z e := by
    have := ((sχ.differentiable (by simp)).differentiableAt (x := z)).hasFDerivAt.mul
      ((sτ.differentiable (by simp)).differentiableAt (x := z)).hasFDerivAt
    rw [show fderiv ℝ φ z = _ from this.fderiv]; simp
  by_cases hz : z ∈ K
  · rw [indicator_of_mem hz, ← sub_smul, norm_smul]
    have d : dbar τ z w-dbar φ z w = ((1-χ z : ℝ) : ℂ)*dbar τ z w-(τ z : ℂ)*dbar χ z w := by
      simp only [dbar, dv]; push_cast; ring
    have n : ‖dbar τ z w-dbar φ z w‖ ≤ 2*‖w‖*A*((1-χ z)+‖fderiv ℝ χ z‖) := by
      rw [d]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (h01 z).2)]
      have c₁ := (norm_dbar_le τ z w).trans (mul_le_mul_of_nonneg_left (a₂ z) (by positivity))
      have c₂ := mul_le_mul (a₁ z) (norm_dbar_le χ z w) (norm_nonneg _) A0
      have c₃ := mul_le_mul_of_nonneg_left c₁ (sub_nonneg.mpr (h01 z).2)
      linarith
    refine (mul_le_mul n (bf z) (norm_nonneg _) (by have := (h01 z).2; positivity)).trans (le_of_eq ?_)
    simp only [G, M]; ring
  · have zt : fderiv ℝ τ z = 0 :=
      image_eq_zero_of_notMem_tsupport fun m => hz (interior_subset (sub (tsupport_fderiv_subset ℝ m)))
    have z0 : τ z = 0 := image_eq_zero_of_notMem_tsupport fun m => hz (interior_subset (sub m))
    rw [indicator_of_notMem hz]
    simp [dbar, dv, zt, z0]

/-- Mollification by a smooth kernel with compact support. -/
def blur (κ : E → ℝ) (f : E → F) : E → F := κ ⋆[lsmul ℝ ℝ, μ] f

theorem blur_apply (κ : E → ℝ) (f : E → F) (z : E) : blur μ κ f z = ∫ y, κ (z-y) • f y ∂μ :=
  convolution_lsmul_swap

/-- A mollification of a function which satisfies the weak equation is holomorphic. -/
theorem blur_holo {κ : E → ℝ} (sκ : ContDiff ℝ ∞ κ) (cκ : HasCompactSupport κ) {f : E → F}
    (int : Integrable f μ) {z : E} (weak : ∀ w, ∫ y, dbar (fun y => κ (z-y)) y w • f y ∂μ = 0) :
    DifferentiableAt ℂ (blur μ κ f) z := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have d := cκ.hasFDerivAt_convolution_left (μ := μ) (lsmul ℝ ℝ) (sκ.of_le (by simp) : ContDiff ℝ 1 κ)
    int.locallyIntegrable z
  set D := (fderiv ℝ κ ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL E, μ] f) z with hD
  have cc : Continuous (fderiv ℝ κ) := sκ.continuous_fderiv (by simp)
  obtain ⟨c, hc⟩ := cc.bounded_above_of_compact_support (cκ.fderiv ℝ)
  have ex := (cκ.fderiv ℝ).convolutionExists_left ((lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL E) cc
    int.locallyIntegrable z
  have Dw (w : E) : D w = ∫ y, fderiv ℝ κ (z-y) w • f y ∂μ := by
    rw [hD, convolution_eq_swap, ContinuousLinearMap.integral_apply]
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp [precompL_apply]
    · exact (convolutionExistsAt_iff_integrable_swap.mp ex)
  have iD (w : E) : Integrable (fun y => fderiv ℝ κ (z-y) w • f y) μ := by
    have cw : Continuous fun y => fderiv ℝ κ (z-y) w := by fun_prop
    refine (int.norm.const_mul (c*‖w‖)).mono' (cw.aestronglyMeasurable.smul int.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (((fderiv ℝ κ (z-y)).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _))) (norm_nonneg _)
  have turn (w : E) : D (Complex.I • w) = Complex.I • D w := by
    have h := weak w
    have e (y : E) : dbar (fun y => κ (z-y)) y w • f y = -(fderiv ℝ κ (z-y) w • f y)-
        Complex.I • fderiv ℝ κ (z-y) (Complex.I • w) • f y := by
      have h : HasFDerivAt (fun y => κ (z-y))
          ((fderiv ℝ κ (z-y)).comp (-ContinuousLinearMap.id ℝ E)) y :=
        ((sκ.differentiable (by simp)) (z-y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub z)
      have v (w : E) : fderiv ℝ (fun y => κ (z-y)) y w = -fderiv ℝ κ (z-y) w := by rw [h.fderiv]; simp
      rw [dbar, v, v, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, neg_smul, neg_smul, smul_neg]
      abel
    have i₂ : Integrable (fun y => Complex.I • fderiv ℝ κ (z-y) (Complex.I • w) • f y) μ := (iD _).smul _
    have i₁ : Integrable (fun y => -(fderiv ℝ κ (z-y) w • f y)) μ := (iD w).neg
    rw [integral_congr_ae (Eventually.of_forall e), integral_sub i₁ i₂, integral_neg, integral_smul,
      ← Dw, ← Dw] at h
    have : D w = -(Complex.I • D (Complex.I • w)) := by
      rw [sub_eq_zero] at h
      rw [← h, neg_neg]
    rw [this, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  let L : E →L[ℂ] F :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun a w => by
        have h : a • w = a.re • w+a.im • Complex.I • w := by
          rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
        rw [h, D.map_add, D.map_smul, D.map_smul, turn, RingHom.id_apply]
        rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
      cont := D.continuous }
  exact (hasFDerivAt_of_restrictScalars ℝ (f' := L) d (by ext w; rfl)).differentiableAt

/-- The mean value property for a radial kernel. -/
theorem radial_mean {κ : E → ℝ} (kκ : Continuous κ) (cκ : HasCompactSupport κ) {r : ℝ}
    (sub : ∀ t, r < ‖t‖ → κ t = 0) (rad : ∀ (a : ℂ) (t : E), ‖a‖ = 1 → κ (a • t) = κ t) {h : E → F}
    (ch : Continuous h) {z : E} (dh : ∀ y ∈ closedBall z r, DifferentiableAt ℂ h y) :
    ∫ t, κ t • h (z-t) = (∫ t, κ t) • h z := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  let L := tsupport κ
  have cL : IsCompact L := cκ
  have onL (a : ℂ) : ∫ t in L, κ t • h (z-a • t) = ∫ t, κ t • h (z-a • t) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    rw [image_eq_zero_of_notMem_tsupport ht, zero_smul]
  -- invariance under rotation
  have rot (a : ℂ) (ha : ‖a‖ = 1) : ∫ t, κ t • h (z-a • t) = ∫ t, κ t • h (z-t) := by
    have a0 : a ≠ 0 := fun e => by rw [e, norm_zero] at ha; exact zero_ne_one ha
    let e : E ≃ₗᵢ[ℝ] E := ⟨(LinearEquiv.smulOfNeZero ℂ E a a0).restrictScalars ℝ, fun t => by
      change ‖a • t‖ = ‖t‖
      rw [norm_smul, ha, one_mul]⟩
    have := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
      (fun t => κ t • h (z-t))
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    change _ = κ (a • t) • h (z-a • t)
    rw [rad a t ha]
  have circ (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by simp
  have cc := continuous_circleMap 0 1
  have swap : ∫ θ in Ioc 0 (2*π), ∫ t in L, κ t • h (z-circleMap 0 1 θ • t) =
      ∫ t in L, ∫ θ in Ioc 0 (2*π), κ t • h (z-circleMap 0 1 θ • t) := by
    refine integral_integral_swap ?_
    rw [Measure.prod_restrict]
    have : IntegrableOn (Function.uncurry fun (θ : ℝ) (t : E) => κ t • h (z-circleMap 0 1 θ • t))
        (Icc 0 (2*π) ×ˢ L) (volume.prod volume) := by
      refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod cL) (Continuous.continuousOn ?_)
      unfold Function.uncurry
      fun_prop
    exact this.mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have p0 : (0 : ℝ) < 2*π := by positivity
  have left : ∫ θ in Ioc 0 (2*π), ∫ t in L, κ t • h (z-circleMap 0 1 θ • t) =
      (2*π) • ∫ t, κ t • h (z-t) := by
    rw [integral_congr_ae (Eventually.of_forall fun θ => (onL _).trans (rot _ (circ θ)))]
    simp [p0.le]
  have right : ∫ t in L, ∫ θ in Ioc 0 (2*π), κ t • h (z-circleMap 0 1 θ • t) =
      (2*π) • (∫ t, κ t) • h z := by
    have e (t : E) : ∫ θ in Ioc 0 (2*π), κ t • h (z-circleMap 0 1 θ • t) = (2*π) • κ t • h z := by
      by_cases ht : r < ‖t‖
      · simp [sub t ht]
      rw [not_lt] at ht
      have near {a : ℂ} (ha : ‖a‖ ≤ 1) : z-a • t ∈ closedBall z r := by
        rw [mem_closedBall_iff_norm, sub_sub_cancel_left, norm_neg, norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans ht
      have dc : DiffContOnCl ℂ (fun a : ℂ => h (z-a • t)) (ball 0 |1|) := by
        rw [abs_one]
        refine DifferentiableOn.diffContOnCl fun a ha => ?_
        rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at ha
        exact ((dh _ (near ha)).comp a ((differentiableAt_const _).sub
          (differentiableAt_id.smul_const t))).differentiableWithinAt
      have := dc.circleAverage
      rw [Real.circleAverage_def, zero_smul, sub_zero, intervalIntegral.integral_of_le p0.le] at this
      rw [integral_smul, ← this, smul_comm (2*π), smul_smul (2*π), mul_inv_cancel₀ p0.ne', one_smul]
    rw [integral_congr_ae (Eventually.of_forall e), integral_smul, integral_smul_const]
    congr 2
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => image_eq_zero_of_notMem_tsupport ht
  rw [left, right] at swap
  exact smul_right_injective F p0.ne' swap

/-- A radial kernel. -/
theorem exists_radial {r : ℝ} (r0 : 0 < r) : ∃ κ : E → ℝ, ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧
    (∀ t, r < ‖t‖ → κ t = 0) ∧ (∀ (a : ℂ) (t : E), ‖a‖ = 1 → κ (a • t) = κ t) ∧ ∫ t, κ t = 1 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  let κ : E → ℝ := fun t => Real.smoothTransition (1-‖t‖^2/r^2)
  have sκ : ContDiff ℝ ∞ κ := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))
  have off (t : E) (ht : r < ‖t‖) : κ t = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [sub_nonpos, one_le_div (by positivity)]
    nlinarith
  have cκ : HasCompactSupport κ := HasCompactSupport.intro (isCompact_closedBall 0 r) fun t ht =>
    off t (by simpa using ht)
  have pos : 0 < ∫ t, κ t := by
    refine sκ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero cκ
      (fun t => Real.smoothTransition.nonneg _) (x := 0) ?_
    simp [κ, Real.smoothTransition.one]
  refine ⟨fun t => κ t*(∫ t, κ t)⁻¹, sκ.mul contDiff_const, cκ.mul_right, fun t ht => by
    simp only [off t ht, zero_mul], fun a t ha => ?_, ?_⟩
  · simp only [κ, norm_smul, ha, one_mul]
  · rw [integral_mul_const, mul_inv_cancel₀ pos.ne']

/-- A bounded holomorphic function outside a thin set extends across it. -/
theorem extend_holo {f : E → F} {S : Set E} {z₀ : E} {R B : ℝ} (R0 : 0 < R) (oO : IsOpen (ball z₀ R \ S))
    (thin : Thin volume S (closedBall z₀ R)) (cf : ∀ z ∈ ball z₀ R \ S, ContDiffAt ℂ 1 f z)
    (B0 : 0 ≤ B) (bf : ∀ z ∈ ball z₀ R \ S, ‖f z‖ ≤ B) :
    ∃ g : E → F, DifferentiableOn ℂ g (ball z₀ (R/2)) ∧ ∀ z ∈ ball z₀ (R/2) \ S, g z = f z := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  let O := ball z₀ R \ S
  let f₀ : E → F := O.indicator f
  have cK : IsCompact (closedBall z₀ R) := isCompact_closedBall z₀ R
  have near {z : E} (hz : z ∈ O) : f₀ =ᶠ[𝓝 z] f := by
    filter_upwards [oO.mem_nhds hz] with y hy using indicator_of_mem hy f
  have b₀ (z) : ‖f₀ z‖ ≤ B := by
    by_cases hz : z ∈ O
    · rw [show f₀ z = f z from indicator_of_mem hz f]; exact bf z hz
    · rw [show f₀ z = 0 from indicator_of_notMem hz f, norm_zero]; exact B0
  have int : Integrable f₀ := by
    rw [integrable_indicator_iff oO.measurableSet]
    refine ⟨?_, .restrict_of_bounded (C := B) ((measure_mono
      (sdiff_subset.trans ball_subset_closedBall)).trans_lt cK.measure_lt_top) ?_⟩
    · exact ContinuousOn.aestronglyMeasurable (fun z hz => (cf z hz).continuousAt.continuousWithinAt)
        oO.measurableSet
    · exact (ae_restrict_iff' oO.measurableSet).mpr (Eventually.of_forall bf)
  have ker {κ : E → ℝ} {r : ℝ} (hκ : ∀ t, r < ‖t‖ → κ t = 0) (z : E) :
      tsupport (fun y => κ (z-y)) ⊆ closedBall z r := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    rw [mem_closedBall_iff_norm, ← not_lt]
    exact fun h => hy (hκ _ (by rwa [norm_sub_rev]))
  have holo {κ : E → ℝ} (sκ : ContDiff ℝ ∞ κ) (cκ : HasCompactSupport κ) {r : ℝ} (hκ : ∀ t, r < ‖t‖ → κ t = 0)
      {z : E} (hz : closedBall z r ⊆ ball z₀ R) : DifferentiableAt ℂ (blur volume κ f₀) z := by
    refine blur_holo volume sκ cκ int fun w => ?_
    refine weak_dbar volume (O := O) (S := S) (B := B) (by rw [interior_closedBall _ R0.ne']) cK thin
      (fun y hy => (cf y hy).congr_of_eventuallyEq (near hy)) B0 b₀ int
      (sκ.comp (contDiff_const.sub contDiff_id)) ?_ ?_ w
    · exact (isCompact_closedBall z r).of_isClosed_subset (isClosed_tsupport _) (ker hκ z)
    · rw [interior_closedBall _ R0.ne']; exact (ker hκ z).trans hz
  obtain ⟨κ, sκ, cκ, hκ, rad, one⟩ := exists_radial (E := E) (r := R/4) (by positivity)
  have room {z : E} (hz : z ∈ ball z₀ (R/2)) {y : E} (hy : y ∈ closedBall z (R/4)) {r : ℝ} (hr : r ≤ R/8) :
      closedBall y r ⊆ ball z₀ R := fun x hx => by
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hy hx
    linarith [dist_triangle x y z₀, dist_triangle y z z₀]
  refine ⟨blur volume κ f₀, fun z hz => (holo sκ cκ hκ fun x hx => ?_).differentiableWithinAt, fun z hz => ?_⟩
  · exact room hz hx (r := 0) (by positivity) (mem_closedBall_self le_rfl)
  have zO : z ∈ O := ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
  -- small mollifications
  let ρ (n : ℕ) : ContDiffBump (0 : E) := ⟨step n*(R/8)/2, step n*(R/8), by have := step_pos n; positivity,
    by have := step_pos n; have : 0 < step n*(R/8) := by positivity
       linarith⟩
  have out : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0) := step_lim (R/8)
  let v (n : ℕ) : E → F := blur volume ((ρ n).normed volume) f₀
  have cv (n) : Continuous (v n) := ((ρ n).hasCompactSupport_normed.contDiff_convolution_left _
    ((ρ n).contDiff_normed (n := 1)) int.locallyIntegrable).continuous
  have bv (n) (y) : ‖v n y‖ ≤ B := by
    have e : v n y = ∫ t, (ρ n).normed volume t • f₀ (y-t) := rfl
    have one : ∫ t, (ρ n).normed volume t*B = B := by rw [integral_mul_const, (ρ n).integral_normed, one_mul]
    rw [e, ← one]
    refine norm_integral_le_of_norm_le ((ρ n).integrable_normed.mul_const _) (Eventually.of_forall fun t => ?_)
    rw [norm_smul, Real.norm_of_nonneg ((ρ n).nonneg_normed t)]
    exact mul_le_mul_of_nonneg_left (b₀ _) ((ρ n).nonneg_normed t)
  have dv (n) (y) (hy : y ∈ closedBall z (R/4)) : DifferentiableAt ℂ (v n) y := by
    refine holo (ρ n).contDiff_normed (ρ n).hasCompactSupport_normed (r := (ρ n).rOut) (fun t ht => ?_)
      (room hz.1 hy (mul_le_of_le_one_left (by positivity) (step_le n)))
    refine image_eq_zero_of_notMem_tsupport fun m => ?_
    rw [(ρ n).tsupport_normed_eq, mem_closedBall_zero_iff] at m
    exact absurd m (not_le.mpr ht)
  have mean (n) : ∫ y, κ (z-y) • v n y = v n z := by
    have := radial_mean sκ.continuous cκ hκ rad (cv n) (dv n)
    rw [one, one_smul] at this
    rw [← this]
    exact (blur_apply volume κ (v n) z).symm
  have lim₁ : Tendsto (fun n => ∫ y, κ (z-y) • v n y) atTop (𝓝 (∫ y, κ (z-y) • f₀ y)) := by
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
  have lim₂ : Tendsto (fun n => v n z) atTop (𝓝 (f₀ z)) := by
    refine ContDiffBump.convolution_tendsto_right (φ := ρ) (g := fun _ => f₀) (k := fun _ => z) out
      (Eventually.of_forall fun _ => int.aestronglyMeasurable) ?_ tendsto_const_nhds
    have c : ContinuousAt f₀ z := (cf z zO).continuousAt.congr (near zO).symm
    exact c.tendsto.comp tendsto_snd
  simp only [mean] at lim₁
  rw [blur_apply, tendsto_nhds_unique lim₁ lim₂]
  exact (near zO).self_of_nhds
end HarmonicMaps
