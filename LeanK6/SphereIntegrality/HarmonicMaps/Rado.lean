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

public import LeanK6.SphereIntegrality.HarmonicMaps.WeakHolomorphy
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Radó's theorem

A continuous function which is holomorphic off its zeros is holomorphic. The
derivative is square integrable off the zeros, by one integration by parts, and
this makes the function weakly holomorphic. -/
noncomputable section
namespace HarmonicMaps
open MeasureTheory Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff ComplexConjugate

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Cauchy–Riemann operator in one direction. -/
def cr (g : E → ℂ) (w z : E) : ℂ := fderiv ℝ g z w+Complex.I*fderiv ℝ g z (Complex.I • w)

theorem cr_mul {g h : E → ℂ} {w z : E} (dg : DifferentiableAt ℝ g z) (dh : DifferentiableAt ℝ h z) :
    cr (fun y => g y*h y) w z = cr g w z*h z+g z*cr h w z := by
  unfold cr
  have e : fderiv ℝ (fun y => g y*h y) z = g z • fderiv ℝ h z+h z • fderiv ℝ g z := fderiv_fun_mul dg dh
  rw [e]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

theorem cr_holo {f : E → ℂ} {w z : E} (h : DifferentiableAt ℂ f z) : cr f w z = 0 := by
  unfold cr
  rw [h.fderiv_restrictScalars ℝ]
  change fderiv ℂ f z w+Complex.I*fderiv ℂ f z (Complex.I • w) = 0
  rw [map_smul, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]; ring

theorem cr_real {τ : E → ℝ} {w z : E} (h : DifferentiableAt ℝ τ z) : cr (fun y => (τ y : ℂ)) w z = dbar τ z w := by
  unfold cr dbar
  have := (Complex.ofRealCLM.hasFDerivAt.comp z h.hasFDerivAt).fderiv
  rw [show fderiv ℝ (fun y => (τ y : ℂ)) z = _ from this]
  rfl

theorem cr_conj {f : E → ℂ} {w z : E} (h : DifferentiableAt ℂ f z) :
    cr (fun y => conj (f y)) w z = 2*conj (fderiv ℂ f z w) := by
  unfold cr
  have := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z (h.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [show fderiv ℝ (fun y => conj (f y)) z = _ from this]
  change conj (fderiv ℂ f z w)+Complex.I*conj (fderiv ℂ f z (Complex.I • w)) = _
  rw [map_smul, smul_eq_mul, map_mul, Complex.conj_I, ← mul_assoc]
  linear_combination (-conj (fderiv ℂ f z w))*Complex.I_mul_I

/-- The operator on a function of the square of the absolute value. -/
theorem cr_cut {f : E → ℂ} {w z : E} (h : DifferentiableAt ℂ f z) {η : ℝ → ℝ} (dη : DifferentiableAt ℝ η (Complex.normSq (f z))) :
    DifferentiableAt ℝ (fun y => ((η (Complex.normSq (f y)) : ℝ) : ℂ)) z ∧
      cr (fun y => ((η (Complex.normSq (f y)) : ℝ) : ℂ)) w z =
        ((deriv η (Complex.normSq (f z)) : ℝ) : ℂ)*(2*f z*conj (fderiv ℂ f z w)) := by
  have rf : DifferentiableAt ℝ f z := h.restrictScalars ℝ
  have cf : DifferentiableAt ℝ (fun y => conj (f y)) z := Complex.conjCLE.differentiableAt.comp z rf
  have dn : DifferentiableAt ℝ (fun y => Complex.normSq (f y)) z := by
    have : (fun y => Complex.normSq (f y)) = fun y => (f y*conj (f y)).re := by
      funext y; rw [Complex.mul_conj, Complex.ofReal_re]
    rw [this]
    exact Complex.reCLM.differentiableAt.comp z (rf.mul cf)
  have dc : HasFDerivAt (fun y => η (Complex.normSq (f y)))
      (deriv η (Complex.normSq (f z)) • fderiv ℝ (fun y => Complex.normSq (f y)) z) z :=
    dη.hasDerivAt.comp_hasFDerivAt z dn.hasFDerivAt
  refine ⟨Complex.ofRealCLM.differentiableAt.comp z dc.differentiableAt, ?_⟩
  have a := cr_mul (w := w) rf cf
  rw [cr_holo h, cr_conj h, zero_mul, zero_add] at a
  simp only [Complex.mul_conj] at a
  rw [cr_real dn] at a
  rw [cr_real dc.differentiableAt]
  have : dbar (fun y => η (Complex.normSq (f y))) z w =
      ((deriv η (Complex.normSq (f z)) : ℝ) : ℂ)*dbar (fun y => Complex.normSq (f y)) z w := by
    unfold dbar
    rw [dc.fderiv]
    simp only [_root_.smul_apply, smul_eq_mul]
    push_cast; ring
  rw [this, a]; ring

section Cut
variable {f : E → ℂ} {O : Set E} (oO : IsOpen O) (cf : ContinuousOn f O)
  (hf : ∀ z ∈ O, f z ≠ 0 → ContDiffAt ℂ ∞ f z)
include oO cf hf

/-- Near a point where the cut is not trivially zero the function is holomorphic. -/
theorem cut_near {θ : ℝ → ℝ} {c : ℝ} (c0 : 0 < c) (hθ : ∀ s < c, θ s = 0) {σ : E → ℝ}
    (sub : tsupport σ ⊆ O) (z : E) :
    (∀ᶠ y in 𝓝 z, θ (Complex.normSq (f y))*σ y = 0) ∨ (z ∈ O ∧ f z ≠ 0) := by
  by_cases hz : z ∈ tsupport σ
  · by_cases h0 : f z = 0
    · left
      have c₁ : ContinuousAt (fun y => Complex.normSq (f y)) z :=
        Complex.continuous_normSq.continuousAt.comp (cf.continuousAt (oO.mem_nhds (sub hz)))
      have : ∀ᶠ y in 𝓝 z, Complex.normSq (f y) < c := c₁.eventually_lt continuousAt_const (by simpa [h0] using c0)
      filter_upwards [this] with y hy
      rw [hθ _ hy, zero_mul]
    · exact .inr ⟨sub hz, h0⟩
  · left
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
    rw [hy, Pi.zero_apply, mul_zero]

theorem cut_continuous {θ : ℝ → ℝ} (cθ : Continuous θ) {c : ℝ} (c0 : 0 < c) (hθ : ∀ s < c, θ s = 0) {σ : E → ℝ}
    (cσ : Continuous σ) (sub : tsupport σ ⊆ O) {G : E → ℂ} (cG : ∀ z ∈ O, f z ≠ 0 → ContinuousAt G z) :
    Continuous fun z => ((θ (Complex.normSq (f z))*σ z : ℝ) : ℂ)*G z := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  rcases cut_near oO cf hf c0 hθ sub z with h | ⟨h, h'⟩
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [h] with y hy
    rw [hy, Complex.ofReal_zero, zero_mul]
  · have a : ContinuousAt f z := (hf z h h').continuousAt
    have b : ContinuousAt (fun y => θ (Complex.normSq (f y))) z :=
      (cθ.comp Complex.continuous_normSq).continuousAt.comp a
    exact (Complex.continuous_ofReal.continuousAt.comp (b.mul cσ.continuousAt)).mul (cG z h h')

omit oO cf hf in
theorem cut_support {θ : ℝ → ℝ} {σ : E → ℝ} (kσ : HasCompactSupport σ) (G : E → ℂ) :
    HasCompactSupport fun z => ((θ (Complex.normSq (f z))*σ z : ℝ) : ℂ)*G z := by
  refine kσ.mono fun z hz => ?_
  contrapose hz
  rw [Function.notMem_support] at hz ⊢
  rw [hz, mul_zero, Complex.ofReal_zero, zero_mul]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℂ E]

/-- The integrated Cauchy–Riemann operator of a cut function. -/
theorem cut_zero {η : ℝ → ℝ} (sη : ContDiff ℝ ∞ η) {c : ℝ} (c0 : 0 < c) (hη : ∀ s < c, η s = 0) {σ : E → ℝ}
    (sσ : ContDiff ℝ ∞ σ) (kσ : HasCompactSupport σ) (sub : tsupport σ ⊆ O) {G G' : E → ℂ} {w : E}
    (sG : ∀ z ∈ O, f z ≠ 0 → ContDiffAt ℝ 1 G z) (dG : ∀ z ∈ O, f z ≠ 0 → cr G w z = G' z) :
    let I : E → ℂ := fun z => ((deriv η (Complex.normSq (f z))*σ z : ℝ) : ℂ)*(2*f z*conj (fderiv ℂ f z w)*G z)+
      (η (Complex.normSq (f z)) : ℂ)*(dbar σ z w*G z)+((η (Complex.normSq (f z))*σ z : ℝ) : ℂ)*G' z
    Integrable I ∧ ∫ z, I z = 0 := by
  intro I
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  let h : E → ℂ := fun z => ((η (Complex.normSq (f z))*σ z : ℝ) : ℂ)*G z
  have dη (s : ℝ) : DifferentiableAt ℝ η s := (sη.differentiable (by simp)) s
  have near := cut_near oO cf hf c0 hη sub
  have sh : ContDiff ℝ 1 h := contDiff_iff_contDiffAt.mpr fun z => by
    rcases near z with h₀ | ⟨h₁, h₂⟩
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [h₀] with y hy
      simp only [h]
      rw [hy, Complex.ofReal_zero, zero_mul]
    · have a : ContDiffAt ℝ 1 f z := ((hf z h₁ h₂).restrict_scalars ℝ).of_le (by simp)
      have b : ContDiffAt ℝ 1 (fun y => Complex.normSq (f y)) z := by
        have : (fun y => Complex.normSq (f y)) = fun y => ‖f y‖^2 := by
          funext y; rw [Complex.normSq_eq_norm_sq]
        rw [this]
        exact a.norm_sq ℝ
      have d : ContDiffAt ℝ 1 (fun y => η (Complex.normSq (f y))*σ y) z :=
        ((sη.of_le (by simp)).contDiffAt.comp z b).mul (sσ.of_le (by simp)).contDiffAt
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z d).mul (sG z h₁ h₂)
  have ch : HasCompactSupport h := cut_support kσ G
  have ihd (e : E) : Integrable (fun z => fderiv ℝ h z e) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ((ch.fderiv ℝ).comp_left (g := fun T : E →L[ℝ] ℂ => T e)
      (_root_.zero_apply e))
    exact (sh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have total : ∫ z, cr h w z = 0 := by
    have dh := sh.differentiable one_ne_zero
    unfold cr
    rw [integral_add (ihd w) ((ihd _).const_mul _), integral_const_mul, integral_deriv_zero volume dh ch w (ihd w),
      integral_deriv_zero volume dh ch _ (ihd _), mul_zero, add_zero]
  have it : Integrable (cr h w) := (ihd w).add ((ihd _).const_mul _)
  suffices e : I = cr h w by rw [e]; exact ⟨it, total⟩
  funext z
  simp only [I]
  by_cases hz : z ∈ O ∧ f z ≠ 0
  · have df := (hf z hz.1 hz.2).differentiableAt (by simp)
    have dG' := (sG z hz.1 hz.2).differentiableAt one_ne_zero
    have dσ := (sσ.differentiable (by simp)) z
    have dσ' : DifferentiableAt ℝ (fun y => (σ y : ℂ)) z := Complex.ofRealCLM.differentiableAt.comp z dσ
    obtain ⟨d₁, e₁⟩ := cr_cut (w := w) df (dη _)
    have e : h = fun y => ((η (Complex.normSq (f y)) : ℝ) : ℂ)*((σ y : ℂ)*G y) := by
      funext y; simp only [h]; push_cast; ring
    rw [e, cr_mul (h := fun y => (σ y : ℂ)*G y) d₁ (dσ'.mul dG'), cr_mul dσ' dG', cr_real dσ, dG z hz.1 hz.2, e₁]
    push_cast; ring
  · have h₀ := (near z).resolve_right hz
    have z₁ : h =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [h₀] with y hy
      simp only [h]
      rw [hy, Complex.ofReal_zero, zero_mul]
    have z₂ : cr h w z = 0 := by
      unfold cr
      rw [z₁.fderiv_eq, fderiv_fun_const]
      simp
    rw [z₂, h₀.self_of_nhds, Complex.ofReal_zero, zero_mul, add_zero]
    by_cases zO : z ∈ O
    · have f0 : f z = 0 := by by_contra k; exact hz ⟨zO, k⟩
      rw [f0, map_zero, hη 0 c0]
      simp
    · have s0 : z ∉ tsupport σ := fun k => zO (sub k)
      have d0 : fderiv ℝ σ z = 0 := image_eq_zero_of_notMem_tsupport fun m => s0 (tsupport_fderiv_subset ℝ m)
      rw [image_eq_zero_of_notMem_tsupport s0]
      simp [dbar, d0]

omit oO cf hf [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℂ E] in
theorem dbar_sq {τ : E → ℝ} (sτ : ContDiff ℝ ∞ τ) (z w : E) : dbar (fun y => τ y^2) z w = 2*τ z*dbar τ z w := by
  have d := ((sτ.differentiable (by simp)) z).hasFDerivAt.pow 2
  unfold dbar
  rw [d.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul]
  push_cast; ring

/-- The energy off the zeros is bounded. -/
theorem cut_energy {η : ℝ → ℝ} (sη : ContDiff ℝ ∞ η) {c : ℝ} (c0 : 0 < c) (hη : ∀ s < c, η s = 0)
    (mη : Monotone η) (h1 : ∀ s, η s ≤ 1) {τ : E → ℝ} (sτ : ContDiff ℝ ∞ τ) (kτ : HasCompactSupport τ)
    (sub : tsupport τ ⊆ O) (w : E) :
    Integrable (fun z => η (Complex.normSq (f z))*τ z^2*‖fderiv ℂ f z w‖^2) ∧
      ∫ z, η (Complex.normSq (f z))*τ z^2*‖fderiv ℂ f z w‖^2 ≤ ∫ z, ‖dbar τ z w‖^2*‖f z‖^2 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have η0 (s) : 0 ≤ η s := by
    rw [← hη (min s 0) ((min_le_right _ _).trans_lt c0)]; exact mη (min_le_left _ _)
  have kσ : HasCompactSupport fun z => τ z^2 := kτ.comp_left (g := fun t : ℝ => t^2) (by simp)
  have sub' : tsupport (fun z => τ z^2) ⊆ O := (closure_mono fun z hz => by
    contrapose hz
    rw [Function.notMem_support] at hz ⊢
    rw [hz]; simp).trans sub
  have sl : ∀ z ∈ O, f z ≠ 0 → ContDiffAt ℂ ∞ (fun y => fderiv ℂ f y w) z := fun z h h' =>
    ((hf z h h').fderiv_right (by simp)).clm_apply contDiffAt_const
  obtain ⟨iI, zI⟩ := cut_zero oO cf hf sη c0 hη (sτ.pow 2) kσ sub' (G := fun z => conj (f z)*fderiv ℂ f z w)
    (G' := fun z => 2*conj (fderiv ℂ f z w)*fderiv ℂ f z w) (w := w)
    (fun z h h' => (Complex.conjCLE.contDiff.contDiffAt.comp z (((hf z h h').restrict_scalars ℝ).of_le (by simp))).mul
      (((sl z h h').restrict_scalars ℝ).of_le (by simp)))
    (fun z h h' => by
      have df := (hf z h h').differentiableAt (by simp)
      have dl := (sl z h h').differentiableAt (by simp)
      rw [cr_mul (g := fun z => conj (f z)) (Complex.conjCLE.differentiableAt.comp z (df.restrictScalars ℝ))
        (dl.restrictScalars ℝ), cr_holo dl, cr_conj df, mul_zero, add_zero])
  have iL : Integrable fun z => η (Complex.normSq (f z))*τ z^2*‖fderiv ℂ f z w‖^2 := by
    have c := cut_continuous oO cf hf sη.continuous c0 hη (sτ.pow 2).continuous sub'
      (G := fun z => ((‖fderiv ℂ f z w‖^2 : ℝ) : ℂ)) fun z h h' =>
        Complex.continuous_ofReal.continuousAt.comp ((sl z h h').continuousAt.norm.pow 2)
    have i := (c.integrable_of_hasCompactSupport (μ := volume) (cut_support kσ _)).re
    refine i.congr (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [← Complex.ofReal_mul]; rfl
  have iR : Integrable fun z => ‖dbar τ z w‖^2*‖f z‖^2 := by
    have kd : HasCompactSupport fun z => dbar τ z w := by
      refine (kτ.fderiv ℝ).mono fun z hz => ?_
      contrapose hz
      rw [Function.notMem_support] at hz ⊢
      simp [dbar, hz]
    have sd : tsupport (fun z => dbar τ z w) ⊆ O := (closure_minimal (fun z hz => by
      by_contra k
      have : fderiv ℝ τ z = 0 := image_eq_zero_of_notMem_tsupport fun m => k (tsupport_fderiv_subset ℝ m)
      exact hz (by simp [dbar, this])) (isClosed_tsupport τ)).trans sub
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · refine continuous_iff_continuousAt.mpr fun z => ?_
      by_cases hz : z ∈ tsupport fun z => dbar τ z w
      · exact ((dbar_continuous sτ w).continuousAt.norm.pow 2).mul
          ((cf.continuousAt (oO.mem_nhds (sd hz))).norm.pow 2)
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
        rw [hy]; simp
    · refine kd.mono fun z hz => ?_
      contrapose hz
      rw [Function.notMem_support] at hz ⊢
      rw [hz]; simp
  refine ⟨iL, ?_⟩
  have re0 := congrArg Complex.re zI
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm iI, Complex.zero_re] at re0
  have iI' := Complex.reCLM.integrable_comp iI
  rw [← add_zero (∫ z, ‖dbar τ z w‖^2*‖f z‖^2), ← re0, ← integral_add iR iI']
  refine integral_mono iL (iR.add iI') fun z => ?_
  beta_reduce
  set l := fderiv ℂ f z w
  set a := Complex.normSq (f z)
  have e : Complex.reCLM (((deriv η a*τ z^2 : ℝ) : ℂ)*(2*f z*conj l*(conj (f z)*l))+
      (η a : ℂ)*(dbar (fun y => τ y^2) z w*(conj (f z)*l))+((η a*τ z^2 : ℝ) : ℂ)*(2*conj l*l)) =
      2*(deriv η a*τ z^2)*a*‖l‖^2+η a*(2*τ z*dbar τ z w*(conj (f z)*l)).re+2*(η a*τ z^2)*‖l‖^2 := by
    have e₁ : 2*f z*conj l*(conj (f z)*l) = ((2*a*‖l‖^2 : ℝ) : ℂ) := by
      push_cast
      rw [← Complex.mul_conj' l, show (a : ℂ) = f z*conj (f z) from (Complex.mul_conj _).symm]; ring
    have e₂ : 2*conj l*l = ((2*‖l‖^2 : ℝ) : ℂ) := by
      push_cast
      rw [← Complex.mul_conj' l]; ring
    rw [dbar_sq sτ, e₁, e₂, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.add_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    ring
  rw [e]
  have low : -(τ z^2*‖l‖^2+‖dbar τ z w‖^2*‖f z‖^2) ≤ (2*τ z*dbar τ z w*(conj (f z)*l)).re := by
    have n : ‖2*(τ z : ℂ)*dbar τ z w*(conj (f z)*l)‖ = 2*(|τ z| * ‖l‖)*(‖dbar τ z w‖*‖f z‖) := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj, Complex.norm_ofNat]; ring
    have := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans n.le)
    have q := two_mul_le_add_sq (|τ z| * ‖l‖) (‖dbar τ z w‖*‖f z‖)
    rw [mul_pow, mul_pow, sq_abs] at q
    linarith
  have a0 : 0 ≤ a := Complex.normSq_nonneg _
  have d0 : 0 ≤ deriv η a := mη.deriv_nonneg
  have t₁ : 0 ≤ 2*(deriv η a*τ z^2)*a*‖l‖^2 := by positivity
  have t₂ := mul_le_mul_of_nonneg_left low (η0 a)
  have t₃ : η a*(‖dbar τ z w‖^2*‖f z‖^2) ≤ 1*(‖dbar τ z w‖^2*‖f z‖^2) :=
    mul_le_mul_of_nonneg_right (h1 a) (by positivity)
  linarith

omit oO cf hf [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℂ E] in
/-- The cuts. -/
theorem exists_cuts : ∃ (η : ℕ → ℝ → ℝ) (M : ℝ), 0 ≤ M ∧ (∀ n, ContDiff ℝ ∞ (η n)) ∧ (∀ (n : ℕ), ∀ s < ((n : ℝ)+1)⁻¹, η n s = 0) ∧
    (∀ n, Monotone (η n)) ∧ (∀ n s, η n s ≤ 1) ∧ (∀ n s, 0 ≤ s → deriv (η n) s*s ≤ M) ∧
      ∀ s > 0, ∀ᶠ n in atTop, η n s = 1 ∧ deriv (η n) s = 0 := by
  let T := Real.smoothTransition
  have sT : ContDiff ℝ ∞ T := Real.smoothTransition.contDiff
  have cT : Continuous (deriv T) := sT.continuous_deriv (by simp)
  have T0 : ∀ s < 0, deriv T s = 0 := fun s hs => by
    have : T =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hs] with y hy using Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [this.deriv_eq, deriv_const]
  have T1 : ∀ s > 1, deriv T s = 0 := fun s hs => by
    have : T =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with y hy using Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [this.deriv_eq, deriv_const]
  obtain ⟨M, hM⟩ := cT.bounded_above_of_compact_support (HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun s hs => by
    rw [mem_Icc, not_and_or, not_le, not_le] at hs
    exact hs.elim (T0 s) (T1 s))
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have T' (s : ℝ) : 0 ≤ deriv T s := Real.smoothTransition.monotone.deriv_nonneg
  have dη (n : ℕ) (s : ℝ) : deriv (fun s => T (((n : ℝ)+1)*s-1)) s = deriv T (((n : ℝ)+1)*s-1)*((n : ℝ)+1) := by
    have a : HasDerivAt (fun s : ℝ => ((n : ℝ)+1)*s-1) ((n : ℝ)+1) s := by
      simpa using ((hasDerivAt_id s).const_mul ((n : ℝ)+1)).sub_const 1
    exact (((sT.differentiable (by simp)) _).hasDerivAt.comp s a).deriv
  refine ⟨fun n s => T (((n : ℝ)+1)*s-1), 2*M, by positivity, fun n => sT.comp (by fun_prop), fun n s hs => ?_, fun n s t h => ?_,
    fun n s => Real.smoothTransition.le_one _, fun n s s0 => ?_, fun s s0 => ?_⟩
  · refine Real.smoothTransition.zero_of_nonpos ?_
    have := mul_lt_mul_of_pos_left hs (by positivity : (0 : ℝ) < (n : ℝ)+1)
    rw [mul_inv_cancel₀ (by positivity)] at this
    linarith
  · refine Real.smoothTransition.monotone ?_
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (n : ℝ)+1)
    linarith
  · rw [dη]
    by_cases h : ((n : ℝ)+1)*s-1 ≤ 1
    · have a := (le_abs_self _).trans (hM (((n : ℝ)+1)*s-1))
      have b := mul_le_mul a (by linarith : ((n : ℝ)+1)*s ≤ 2) (by positivity) M0
      linarith
    · rw [T1 _ (not_le.mp h)]; simpa using M0
  · obtain ⟨N, hN⟩ := exists_nat_gt (2/s)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h : 1 < ((n : ℝ)+1)*s-1 := by
      rw [div_lt_iff₀ s0] at hN
      have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      nlinarith
    exact ⟨Real.smoothTransition.one_of_one_le h.le, by rw [dη, T1 _ h, zero_mul]⟩

/-- The weak equation across the zeros. -/
theorem rado_weak {τ : E → ℝ} (sτ : ContDiff ℝ ∞ τ) (kτ : HasCompactSupport τ) (sub : tsupport τ ⊆ O) (w : E) :
    ∫ z, dbar τ z w • f z = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨η, M, M0, sη, hη, mη, h1, hM, lim⟩ := exists_cuts
  have η0 (n s) : 0 ≤ η n s := by
    rw [← hη n (min s 0) ((min_le_right _ _).trans_lt (by positivity))]; exact mη n (min_le_left _ _)
  -- the derivative is square integrable
  obtain ⟨V, oV, tV, VO, cV⟩ := exists_open_between_and_isCompact_closure kτ.isCompact oO sub
  obtain ⟨χ, sχ, rχ, supχ, oneχ⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) oV (isClosed_tsupport τ) tV
  have kχ : HasCompactSupport χ := by rw [HasCompactSupport, tsupport, supχ]; exact cV
  have subχ : tsupport χ ⊆ O := by rw [tsupport, supχ]; exact VO
  let l : E → ℝ := fun z => ‖fderiv ℂ f z w‖
  let G (n : ℕ) (z : E) : ℝ := η n (Complex.normSq (f z))*χ z^2*l z^2
  let g : E → ℝ := fun z => open Classical in if f z = 0 then 0 else χ z^2*l z^2
  have en (n) := cut_energy oO cf hf (sη n) (by positivity : 0 < ((n : ℝ)+1)⁻¹) (hη n) (mη n) (h1 n) sχ kχ subχ w
  have G0 (n z) : 0 ≤ G n z := by have := η0 n (Complex.normSq (f z)); positivity
  have Gg (z) : Tendsto (fun n => G n z) atTop (𝓝 (g z)) := by
    by_cases h : f z = 0
    · have : ∀ n, G n z = g z := fun n => by simp [G, g, h, hη n 0 (by positivity)]
      simp only [this]; exact tendsto_const_nhds
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [lim _ (Complex.normSq_pos.mpr h)] with n hn
      simp [G, g, h, hn.1]
  have ig : Integrable g := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (en n).1.aestronglyMeasurable) (Eventually.of_forall Gg), ?_⟩
    have fat : ∫⁻ z, ‖g z‖ₑ ≤ liminf (fun n => ∫⁻ z, ‖G n z‖ₑ) atTop := by
      have := lintegral_liminf_le' (μ := (volume : Measure E)) (u := atTop) (f := fun n z => ‖G n z‖ₑ)
        fun n => (en n).1.aestronglyMeasurable.eNorm
      refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) this
      exact ((Gg z).eNorm.liminf_eq).symm
    refine (fat.trans (b := _) (c := ENNReal.ofReal (∫ z, ‖dbar χ z w‖^2*‖f z‖^2)) ?_).trans_lt ENNReal.ofReal_lt_top
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (en n).1]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun z => ?_))) (en n).2)
    exact Real.norm_of_nonneg (G0 n z)
  -- the equation for the cut functions
  let I (n : ℕ) (z : E) : ℂ := ((deriv (η n) (Complex.normSq (f z))*τ z : ℝ) : ℂ)*(2*f z*conj (fderiv ℂ f z w)*f z)+
      (η n (Complex.normSq (f z)) : ℂ)*(dbar τ z w*f z)+((η n (Complex.normSq (f z))*τ z : ℝ) : ℂ)*0
  have eq (n) : Integrable (I n) ∧ ∫ z, I n z = 0 := cut_zero oO cf hf (sη n) (by positivity : 0 < ((n : ℝ)+1)⁻¹) (hη n) sτ kτ sub
    (G := f) (G' := fun _ => 0) (fun z h h' => ((hf z h h').restrict_scalars ℝ).of_le (by simp))
    (fun z h h' => cr_holo ((hf z h h').differentiableAt (by simp)))
  obtain ⟨C, hC⟩ := sτ.continuous.bounded_above_of_compact_support kτ
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have kd : HasCompactSupport fun z => dbar τ z w := by
    refine (kτ.fderiv ℝ).mono fun z hz => ?_
    contrapose hz
    rw [Function.notMem_support] at hz ⊢
    simp [dbar, hz]
  have sd : tsupport (fun z => dbar τ z w) ⊆ O := (closure_minimal (fun z hz => by
    by_contra k
    have : fderiv ℝ τ z = 0 := image_eq_zero_of_notMem_tsupport fun m => k (tsupport_fderiv_subset ℝ m)
    exact hz (by simp [dbar, this])) (isClosed_tsupport τ)).trans sub
  have id : Integrable fun z => dbar τ z w*f z := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (kd.mul_right)
    refine continuous_iff_continuousAt.mpr fun z => ?_
    by_cases hz : z ∈ tsupport fun z => dbar τ z w
    · exact (dbar_continuous sτ w).continuousAt.mul (cf.continuousAt (oO.mem_nhds (sd hz)))
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
      rw [hy]; simp
  have iτ : Integrable τ := sτ.continuous.integrable_of_hasCompactSupport kτ
  have dom (n z) : ‖I n z‖ ≤ 2*M*(‖τ z‖+C*g z)+‖dbar τ z w*f z‖ := by
    have g0 : 0 ≤ g z := by simp only [g]; split_ifs <;> positivity
    simp only [I, mul_zero, add_zero]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · by_cases h : f z = 0
      · rw [h]; simp; positivity
      have a0 := Complex.normSq_nonneg (f z)
      have d0 : 0 ≤ deriv (η n) (Complex.normSq (f z)) := (mη n).deriv_nonneg
      have e : ‖((deriv (η n) (Complex.normSq (f z))*τ z : ℝ) : ℂ)*(2*f z*conj (fderiv ℂ f z w)*f z)‖ =
          2*(deriv (η n) (Complex.normSq (f z))*Complex.normSq (f z))*(‖τ z‖*l z) := by
        rw [norm_mul, Complex.norm_real, norm_mul, Real.norm_of_nonneg d0, Complex.normSq_eq_norm_sq]
        simp only [norm_mul, RCLike.norm_conj, Complex.norm_ofNat, l]; ring
      have b : ‖τ z‖*l z ≤ ‖τ z‖+C*g z := by
        by_cases hz : z ∈ tsupport τ
        · have one : χ z = 1 := (oneχ z).mp hz
          have : g z = l z^2 := by simp [g, h, one]
          rw [this]
          have q : l z ≤ 1+l z^2 := by nlinarith [sq_nonneg (l z-1)]
          have := mul_le_mul_of_nonneg_left q (norm_nonneg (τ z))
          have := mul_le_mul_of_nonneg_right (hC z) (sq_nonneg (l z))
          linarith
        · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero, zero_mul]; positivity
      rw [e]
      have l0 : 0 ≤ l z := norm_nonneg _
      have := mul_le_mul (hM n _ a0) b (by positivity) M0
      linarith
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (η0 n _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (h1 n _)
  have L : Tendsto (fun n => ∫ z, I n z) atTop (𝓝 (∫ z, dbar τ z w*f z)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => (eq n).1.aestronglyMeasurable)
      (((iτ.norm.add (ig.const_mul C)).const_mul (2*M)).add id.norm) (fun n => Eventually.of_forall (dom n))
      (Eventually.of_forall fun z => ?_)
    by_cases h : f z = 0
    · have : ∀ n, I n z = dbar τ z w*f z := fun n => by simp [I, h]
      simp only [this]; exact tendsto_const_nhds
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [lim _ (Complex.normSq_pos.mpr h)] with n hn
      simp [I, hn.1, hn.2]
  simp only [(eq _).2] at L
  exact (tendsto_nhds_unique tendsto_const_nhds L).symm
end Cut

/-- **Radó's theorem.** -/
theorem rado [FiniteDimensional ℂ E] {f : E → ℂ} {O : Set E} (oO : IsOpen O) (cf : ContinuousOn f O)
    (hf : ∀ z ∈ O, f z ≠ 0 → ContDiffAt ℂ ∞ f z) {z : E} (hz : z ∈ O) : ContDiffAt ℂ ∞ f z := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨R, R0, hR⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (oO.mem_nhds hz)
  have cK := isCompact_closedBall z R
  let f₀ := (closedBall z R).indicator f
  have same {y : E} (hy : y ∈ ball z R) : f₀ =ᶠ[𝓝 y] f := by
    filter_upwards [isOpen_ball.mem_nhds hy] with x hx using indicator_of_mem (ball_subset_closedBall hx) f
  have c₀ : ContinuousOn f₀ (ball z R) := fun y hy =>
    ((cf.continuousAt (oO.mem_nhds (hR (ball_subset_closedBall hy)))).congr (same hy).symm).continuousWithinAt
  obtain ⟨B, hB⟩ := cK.exists_bound_of_continuousOn (cf.mono hR)
  have b₀ (y) : ‖f₀ y‖ ≤ max B 0 := by
    by_cases hy : y ∈ closedBall z R
    · simp only [f₀, indicator_of_mem hy]; exact (hB y hy).trans (le_max_left _ _)
    · simp only [f₀, indicator_of_notMem hy, norm_zero]; exact le_max_right _ _
  have int : Integrable f₀ := (integrable_indicator_iff cK.measurableSet).mpr ((cf.mono hR).integrableOn_compact cK)
  refine (weak_holo R0 int b₀ c₀ (fun τ sτ kτ sub w => ?_) (mem_ball_self (half_pos R0))).congr_of_eventuallyEq
    (same (mem_ball_self R0)).symm
  refine rado_weak isOpen_ball c₀ (fun y hy h => ?_) sτ kτ sub w
  have e := (same hy).self_of_nhds
  exact (hf y (hR (ball_subset_closedBall hy)) (e ▸ h)).congr_of_eventuallyEq (same hy)
end HarmonicMaps
