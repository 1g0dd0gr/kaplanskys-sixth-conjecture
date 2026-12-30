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

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # A kernel of small width in a chart

The kernel `a z a z' η (|z - z'|² / h²)`, with the length computed with the
mean of the metrics at the two points, read in another chart and in the
variable `(z' - z) / h`, is smooth up to `h = 0`. -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

/-- The cutoff in the square of the length. -/
def bell (t : ℝ) : ℝ := Real.smoothTransition ((800-t)/400)

theorem bell_smooth : ContDiff ℝ ∞ bell :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_const.sub contDiff_id).div_const _)
theorem bell_nonneg (t : ℝ) : 0 ≤ bell t := Real.smoothTransition.nonneg _
theorem bell_le (t : ℝ) : bell t ≤ 1 := Real.smoothTransition.le_one _
theorem bell_one {t : ℝ} (h : t ≤ 400) : bell t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
theorem bell_zero {t : ℝ} (h : 800 ≤ t) : bell t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The kernel. -/
def pairK (a : W → ℝ) (B : W → W →L[ℝ] W) (h : ℝ) (z z' : W) : ℝ :=
  a z*a z'*bell (⟪(1/2 : ℝ) • (B z+B z') (h⁻¹ • (z'-z)), h⁻¹ • (z'-z)⟫)

/-- The difference quotient. -/
def quo {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (φ : W → V) (x : ℝ × W × W) : V := ∫ t in (0 : ℝ)..1, fderiv ℝ φ (x.2.1+(t*x.1) • x.2.2) x.2.2

/-- The kernel in another chart. -/
def shape (a : W → ℝ) (B : W → W →L[ℝ] W) (φ : W → W) (D : W → ℝ) (x : ℝ × W × W) : ℝ :=
  a (φ x.2.1)*a (φ (x.2.1+x.1 • x.2.2))*bell (⟪(1/2 : ℝ) • (B (φ x.2.1)+B (φ (x.2.1+x.1 • x.2.2))) (quo φ x), quo φ x⟫)*D (x.2.1+x.1 • x.2.2)

theorem quo_eq {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [CompleteSpace V'] {φ : W → V'} {V : Set W} (oV : IsOpen V) (cV : Convex ℝ V) (sφ : ContDiffOn ℝ ∞ φ V) {h : ℝ} {z s : W} (hz : z ∈ V)
    (hz' : z+h • s ∈ V) : h • quo φ (h, z, s) = φ (z+h • s)-φ z := by
  have mem (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : z+(t*h) • s ∈ V := by
    rw [uIcc_of_le zero_le_one] at ht
    have := cV.add_smul_sub_mem hz hz' ht
    rwa [add_sub_cancel_left, smul_smul] at this
  have d (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt (fun t : ℝ => φ (z+(t*h) • s)) (h • fderiv ℝ φ (z+(t*h) • s) s) t := by
    have d₁ : HasDerivAt (fun t : ℝ => z+(t*h) • s) (h • s) t := by
      simpa using (((hasDerivAt_id t).mul_const h).smul_const s).const_add z
    have := ((sφ.contDiffAt (oV.mem_nhds (mem t ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t d₁
    rwa [map_smul] at this
  have c : ContinuousOn (fun t : ℝ => h • fderiv ℝ φ (z+(t*h) • s) s) (uIcc 0 1) := by
    refine continuousOn_const.smul (ContinuousOn.clm_apply ?_ continuousOn_const)
    exact (sφ.continuousOn_fderiv_of_isOpen oV (by simp)).comp (by fun_prop) mem
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable
  rw [intervalIntegral.integral_smul] at this
  simpa [quo] using this

theorem quo_smooth {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {φ : W → V'} {V : Set W} (oV : IsOpen V) (sφ : ContDiffOn ℝ ∞ φ V) {Ω : Set (ℝ × W × W)} (oΩ : IsOpen Ω)
    (h : ∀ x ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1, x.2.1+(t*x.1) • x.2.2 ∈ V) : ContDiffOn ℝ ∞ (quo φ) Ω := by
  refine ContDiffOn.parametric_intervalIntegral (n := ⊤) oΩ (f := fun (x : ℝ × W × W) (t : ℝ) => fderiv ℝ φ (x.2.1+(t*x.1) • x.2.2) x.2.2) ?_
  refine ContDiffOn.clm_apply ?_ (by fun_prop)
  refine (sφ.fderiv_of_isOpen oV (m := ∞) (by simp)).comp (t := V) (by fun_prop) ?_
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  rw [uIcc_of_le zero_le_one] at ht
  exact h x hx t ht

theorem quo_low {φ : W → W} {V : Set W} (oV : IsOpen V) (cV : Convex ℝ V) (sφ : ContDiffOn ℝ ∞ φ V) {L : W →L[ℝ] W} {ℓ : ℝ}
    (hL : ∀ s, ℓ*‖s‖ ≤ ‖L s‖) (near : ∀ z ∈ V, ‖fderiv ℝ φ z-L‖ ≤ ℓ/2) {h : ℝ} {z s : W} (hz : z ∈ V) (hz' : z+h • s ∈ V) :
    ℓ/2*‖s‖ ≤ ‖quo φ (h, z, s)‖ := by
  have mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : z+(t*h) • s ∈ V := by
    have := cV.add_smul_sub_mem hz hz' ht
    rwa [add_sub_cancel_left, smul_smul] at this
  have c : ContinuousOn (fun t : ℝ => fderiv ℝ φ (z+(t*h) • s) s) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.clm_apply ?_ continuousOn_const
    exact (sφ.continuousOn_fderiv_of_isOpen oV (by simp)).comp (by fun_prop) mem
  have e : quo φ (h, z, s)-L s = ∫ t in (0 : ℝ)..1, (fderiv ℝ φ (z+(t*h) • s)-L) s := by
    simp only [sub_apply]
    rw [intervalIntegral.integral_sub c.intervalIntegrable intervalIntegrable_const]
    simp [quo]
  have b : ‖quo φ (h, z, s)-L s‖ ≤ ℓ/2*‖s‖ := by
    rw [e]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ℓ/2*‖s‖) fun t ht => ?_).trans (by simp)
    rw [uIoc_of_le zero_le_one] at ht
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    exact near _ (mem t ⟨ht.1.le, ht.2⟩)
  have := norm_sub_norm_le (L s) (quo φ (h, z, s))
  rw [norm_sub_rev] at this
  linarith [hL s]

/-- The kernel is smooth up to `h = 0`. -/
theorem exists_shape [MeasurableSpace W] [BorelSpace W] {φ : W → W} {V : Set W} (oV : IsOpen V) (V0 : (0 : W) ∈ V) (sφ : ContDiffOn ℝ ∞ φ V)
    (mφ : MapsTo φ V (ball 0 4)) {ℓ : ℝ} (ℓ0 : 0 < ℓ) (hL : ∀ s, ℓ*‖s‖ ≤ ‖fderiv ℝ φ 0 s‖)
    {a : W → ℝ} (sa : ContDiff ℝ ∞ a) (a0 : ∀ z, 0 ≤ a z) (off : ∀ z ∉ closedBall (0 : W) 3, a z = 0)
    {B : W → W →L[ℝ] W} (sB : ContDiffOn ℝ ∞ B (ball 0 4)) {c : ℝ} (c0 : 0 < c)
    (low : ∀ z ∈ closedBall (0 : W) 3, ∀ v, c*‖v‖^2 ≤ ⟪B z v, v⟫) {D : W → ℝ} (sD : ContDiffOn ℝ ∞ D V) (D0 : ∀ z ∈ V, 0 ≤ D z) :
    ∃ r₁ R, 0 < r₁ ∧ 0 < R ∧ ball 0 r₁ ⊆ V ∧ ∀ r, 0 < r → r ≤ r₁/2 → ∀ h₀, 0 < h₀ → h₀*(R+1) ≤ r₁/2 → ∃ G : ℝ × W × W → ℝ,
      ContDiffOn ℝ ∞ G (Ioo (-h₀) h₀ ×ˢ ball 0 r ×ˢ univ) ∧ (∀ h z s, R ≤ ‖s‖ → G (h, z, s) = 0) ∧
      (∀ h ∈ Ioo (-h₀) h₀, ∀ z ∈ ball (0 : W) r, ∀ s, 0 ≤ G (h, z, s)) ∧
      (∀ z ∈ ball (0 : W) r, ∀ s, G (0, z, s) = a (φ z)^2*bell (⟪B (φ z) (fderiv ℝ φ z s), fderiv ℝ φ z s⟫)*D z) ∧
      (∀ h, 0 < h → h < h₀ → ∀ z ∈ ball (0 : W) r, ∀ s, z+h • s ∈ ball (0 : W) r₁ →
        G (h, z, s) = pairK a B h (φ z) (φ (z+h • s))*D (z+h • s)) ∧
      ∀ h, 0 < h → h < h₀ → ∀ z ∈ ball (0 : W) r, ∀ u : W → ℝ,
        ∫ w in ball (0 : W) r₁, pairK a B h (φ z) (φ w)*(u w*D w) = h^finrank ℝ W*∫ s, G (h, z, s)*u (z+h • s) := by
  have cd : ContinuousAt (fderiv ℝ φ) 0 := (sφ.continuousOn_fderiv_of_isOpen oV (by simp)).continuousAt (oV.mem_nhds V0)
  obtain ⟨r₁, r₁0, hr₁⟩ := Metric.mem_nhds_iff.mp (inter_mem (oV.mem_nhds V0) (cd (Metric.closedBall_mem_nhds _ (half_pos ℓ0))))
  have sV : ball 0 r₁ ⊆ V := fun z hz => (hr₁ hz).1
  have near (z : W) (hz : z ∈ ball 0 r₁) : ‖fderiv ℝ φ z-fderiv ℝ φ 0‖ ≤ ℓ/2 := mem_closedBall_iff_norm.mp (hr₁ hz).2
  have sφ' := sφ.mono sV
  let R := √(800/c)*(2/ℓ)
  have R0 : 0 < R := by positivity
  have hR : 800 ≤ c*(ℓ/2*R)^2 := by
    have : ℓ/2*R = √(800/c) := by simp only [R]; field_simp
    rw [this, Real.sq_sqrt (by positivity)]
    exact (mul_div_cancel₀ _ c0.ne').ge
  refine ⟨r₁, R, r₁0, R0, sV, fun r r0 hr h₀ h₀0 hh₀ => ?_⟩
  -- the kernel vanishes for large steps
  have zero {h : ℝ} {z s : W} (hz : z ∈ ball 0 r₁) (hz' : z+h • s ∈ ball 0 r₁) (hs : R ≤ ‖s‖) : shape a B φ D (h, z, s) = 0 := by
    have q := quo_low isOpen_ball (convex_ball _ _) sφ' hL near hz hz'
    simp only [shape]
    by_cases h1 : φ z ∈ closedBall (0 : W) 3
    · by_cases h2 : φ (z+h • s) ∈ closedBall (0 : W) 3
      · have b₁ := low _ h1 (quo φ (h, z, s))
        have b₂ := low _ h2 (quo φ (h, z, s))
        have b₃ : c*(ℓ/2*R)^2 ≤ c*‖quo φ (h, z, s)‖^2 := by
          have : ℓ/2*R ≤ ‖quo φ (h, z, s)‖ := le_trans (by gcongr) q
          gcongr
        rw [bell_zero, mul_zero, zero_mul]
        rw [real_inner_smul_left, add_apply, inner_add_left]
        linarith
      · rw [off _ h2, mul_zero, zero_mul, zero_mul]
    · rw [off _ h1, zero_mul, zero_mul, zero_mul]
  let G (x : ℝ × W × W) : ℝ := if ‖x.2.2‖ < R then shape a B φ D x else 0
  have eG {h : ℝ} {z s : W} (hz : z ∈ ball 0 r₁) (hz' : z+h • s ∈ ball 0 r₁) : G (h, z, s) = shape a B φ D (h, z, s) := by
    by_cases hs : ‖s‖ < R
    · exact ite_eq_left hs
    · rw [zero hz hz' (not_lt.mp hs)]; exact ite_eq_right hs
  have r₁r : ball (0 : W) r ⊆ ball 0 r₁ := ball_subset_ball (by linarith)
  have stay {h t : ℝ} (hh : h ∈ Ioo (-h₀) h₀) (ht : t ∈ Icc (0 : ℝ) 1) {z s : W} (hz : z ∈ ball 0 r) (hs : ‖s‖ < R+1) :
      z+(t*h) • s ∈ ball 0 r₁ := by
    rw [mem_ball_zero_iff] at hz ⊢
    have h₁ : |t*h| ≤ h₀ := by
      rw [abs_mul, abs_of_nonneg ht.1]
      have := abs_lt.mpr hh
      nlinarith [ht.1, ht.2, abs_nonneg h]
    calc ‖z+(t*h) • s‖ ≤ ‖z‖+|t*h| * ‖s‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖z‖+h₀*(R+1) := by gcongr
      _ < r₁ := by linarith
  have stay₁ {h : ℝ} (hh : h ∈ Ioo (-h₀) h₀) {z s : W} (hz : z ∈ ball 0 r) (hs : ‖s‖ < R+1) : z+h • s ∈ ball 0 r₁ := by
    simpa using stay hh (t := 1) ⟨zero_le_one, le_rfl⟩ hz hs
  let Ω : Set (ℝ × W × W) := Ioo (-h₀) h₀ ×ˢ ball 0 r ×ˢ ball 0 (R+1)
  have oΩ : IsOpen Ω := isOpen_Ioo.prod (isOpen_ball.prod isOpen_ball)
  have sm : ContDiffOn ℝ ∞ (shape a B φ D) Ω := by
    have m₁ : MapsTo (fun x : ℝ × W × W => x.2.1) Ω V := fun x hx => sV (r₁r hx.2.1)
    have m₂ : MapsTo (fun x : ℝ × W × W => x.2.1+x.1 • x.2.2) Ω V := fun x hx => sV (stay₁ hx.1 hx.2.1 (mem_ball_zero_iff.mp hx.2.2))
    have s₁ : ContDiffOn ℝ ∞ (fun x : ℝ × W × W => φ x.2.1) Ω := sφ.comp (by fun_prop) m₁
    have s₂ : ContDiffOn ℝ ∞ (fun x : ℝ × W × W => φ (x.2.1+x.1 • x.2.2)) Ω := sφ.comp (by fun_prop) m₂
    have sq : ContDiffOn ℝ ∞ (quo φ) Ω := quo_smooth isOpen_ball sφ' oΩ fun x hx t ht =>
      stay hx.1 ht hx.2.1 (mem_ball_zero_iff.mp hx.2.2)
    have t₁ : ContDiffOn ℝ ∞ (fun x : ℝ × W × W => B (φ x.2.1)) Ω := sB.comp s₁ fun x hx => mφ (m₁ hx)
    have t₂ : ContDiffOn ℝ ∞ (fun x : ℝ × W × W => B (φ (x.2.1+x.1 • x.2.2))) Ω := sB.comp s₂ fun x hx => mφ (m₂ hx)
    refine ((((sa.comp_contDiffOn s₁).mul (sa.comp_contDiffOn s₂)).mul (bell_smooth.comp_contDiffOn ?_))).mul (sD.comp (by fun_prop) m₂)
    exact (((t₁.add t₂).clm_apply sq).const_smul _).inner ℝ sq
  have pos {h : ℝ} {z s : W} (hz : z ∈ ball 0 r₁) (hz' : z+h • s ∈ ball 0 r₁) : 0 ≤ shape a B φ D (h, z, s) :=
    mul_nonneg (mul_nonneg (mul_nonneg (a0 _) (a0 _)) (bell_nonneg _)) (D0 _ (sV hz'))
  have eq {h : ℝ} (h0 : 0 < h) {z s : W} (hz : z ∈ ball 0 r₁) (hz' : z+h • s ∈ ball 0 r₁) :
      shape a B φ D (h, z, s) = pairK a B h (φ z) (φ (z+h • s))*D (z+h • s) := by
    simp only [shape, pairK]
    rw [← quo_eq isOpen_ball (convex_ball _ _) sφ' hz hz', inv_smul_smul₀ h0.ne']
  have out {h : ℝ} (h0 : 0 < h) (hh : h < h₀) {z s : W} (hz : z ∈ ball 0 r) (hz' : z+h • s ∉ ball 0 r₁) : G (h, z, s) = 0 := by
    refine ite_eq_right fun hs => hz' (stay₁ ⟨by linarith, hh⟩ hz ?_)
    change ‖s‖ < R at hs
    linarith
  refine ⟨G, ?_, fun h z s hs => ite_eq_right (not_lt.mpr hs), fun h hh z hz s => ?_, fun z hz s => ?_, fun h h0 hh z hz s hz' => ?_, ?_⟩
  · rintro ⟨h, z, s⟩ ⟨hh, hz, -⟩
    refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_ge ‖s‖ (R+1) with hs | hs
    · have hx : (h, z, s) ∈ Ω := ⟨hh, hz, mem_ball_zero_iff.mpr hs⟩
      refine (sm.contDiffAt (oΩ.mem_nhds hx)).congr_of_eventuallyEq ?_
      filter_upwards [oΩ.mem_nhds hx] with ⟨h', z', s'⟩ ⟨a₁, a₂, a₃⟩
      exact eG (r₁r a₂) (stay₁ a₁ a₂ (mem_ball_zero_iff.mp a₃))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have o : IsOpen {x : ℝ × W × W | R < ‖x.2.2‖} := isOpen_lt continuous_const (by fun_prop)
      filter_upwards [o.mem_nhds (show R < ‖s‖ by linarith)] with x hx
      exact ite_eq_right (not_lt.mpr (le_of_lt hx))
  · by_cases hs : ‖s‖ < R
    · have := stay₁ hh hz (s := s) (by linarith)
      rw [eG (r₁r hz) this]; exact pos (r₁r hz) this
    · exact (ite_eq_right hs).ge
  · have hz' : z+(0 : ℝ) • s ∈ ball 0 r₁ := by rw [zero_smul, add_zero]; exact r₁r hz
    rw [eG (r₁r hz) hz']
    have q : quo φ (0, z, s) = fderiv ℝ φ z s := by simp [quo]
    simp only [shape, q, zero_smul, add_zero]
    have : (1/2 : ℝ) • (B (φ z)+B (φ z)) (fderiv ℝ φ z s) = B (φ z) (fderiv ℝ φ z s) := by rw [add_apply]; module
    rw [this]; ring
  · rw [eG (r₁r hz) hz', eq h0 (r₁r hz) hz']
  · intro h h0 hh z hz u
    rw [← integral_indicator measurableSet_ball]
    set k : W → ℝ := (ball (0 : W) r₁).indicator fun w => pairK a B h (φ z) (φ w)*(u w*D w) with hk
    have e₁ : ∫ w, k w = h^finrank ℝ W*∫ s, k (z+h • s) := by
      have := Measure.integral_comp_smul_of_nonneg (volume : Measure W) (fun s => k (z+s)) h (hR := h0.le)
      rw [this, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, integral_add_left_eq_self]
    rw [e₁]
    congr 1
    refine integral_congr_ae (.of_forall fun s => ?_)
    beta_reduce
    by_cases hz' : z+h • s ∈ ball 0 r₁
    · rw [hk, indicator_of_mem hz', eG (r₁r hz) hz', eq h0 (r₁r hz) hz']; ring
    · rw [hk, indicator_of_notMem hz', out h0 hh hz hz', zero_mul]
end HarmonicMaps
