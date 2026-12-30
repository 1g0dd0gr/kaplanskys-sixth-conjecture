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

public import LeanK6.Rigidity.HarmonicForms.Holo
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Four-point averages and weakly subharmonic functions

The comparison of harmonic norms uses the maximum principle for the largest of
finitely many pluriharmonic functions. The mean over the four points `z ± w`, `z ± i
w` detects the Laplacian along the complex line of `w` up to order two. This gives the
weak inequality.
-/
noncomputable section
namespace HarmonicMaps
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal

section Taylor
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second-order estimate along a segment. -/
theorem line_bound {f : E → ℝ} {y k : E} {c B : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f (y+t • k))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, |fderiv ℝ f (y+t • k) k-fderiv ℝ f y k-t*c| ≤ B) :
    |f (y+k)-f y-fderiv ℝ f y k-c/2| ≤ B := by
  let g : ℝ → ℝ := fun t => f (y+t • k)-t*fderiv ℝ f y k-t^2/2*c
  have dg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt g (fderiv ℝ f (y+t • k) k-fderiv ℝ f y k-t*c) (Icc 0 1) t := by
    have a : HasDerivAt (fun t : ℝ => f (y+t • k)) (fderiv ℝ f (y+t • k) k) t := by
      have l : HasDerivAt (fun t : ℝ => y+t • k) k t := by
        simpa using ((hasDerivAt_id t).smul_const k).const_add y
      exact (hf t ht).hasFDerivAt.comp_hasDerivAt t l
    have b : HasDerivAt (fun t : ℝ => t*fderiv ℝ f y k) (fderiv ℝ f y k) t := by
      simpa using (hasDerivAt_id t).mul_const (fderiv ℝ f y k)
    have d : HasDerivAt (fun t : ℝ => t^2/2*c) (t*c) t := by
      have := (((hasDerivAt_id t).pow 2).div_const 2).mul_const c
      refine this.congr_deriv ?_
      simp only [id, Nat.cast_ofNat]; ring
    exact ((a.sub b).sub d).hasDerivWithinAt
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le dg h
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have e : g 1-g 0 = f (y+k)-f y-fderiv ℝ f y k-c/2 := by
    simp only [g, one_smul, zero_smul, add_zero]; ring
  rw [e] at this
  simpa using this

/-- The Taylor formula of order two, uniformly near a point. -/
theorem taylor₂ {f : E → ℝ} {z : E} (h : ContDiffAt ℝ 2 f z) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ ρ > 0, ∀ y ∈ ball z ρ, ∀ k, ‖k‖ < ρ →
      |f (y+k)-f y-fderiv ℝ f y k-fderiv ℝ (fderiv ℝ f) z k k/2| ≤ ε*‖k‖^2 := by
  have one : ContDiffAt ℝ 1 (fderiv ℝ f) z := h.fderiv_right (by norm_num)
  have strict := (one.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.def ε0
  have diff : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
    (h.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  obtain ⟨a, a0, ha⟩ := Metric.eventually_nhds_iff_ball.mp diff
  obtain ⟨b, b0, hb⟩ := Metric.eventually_nhds_iff_ball.mp strict
  have inside {ρ : ℝ} (hρ : min a b ≤ ρ) {y k : E} (hy : y ∈ ball z (min a b/2))
      (hk : ‖k‖ < min a b/2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : y+t • k ∈ ball z ρ := by
    rw [mem_ball_iff_norm] at hy ⊢
    have e : y+t • k-z = (y-z)+t • k := by abel
    have s : ‖t • k‖ ≤ ‖k‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    rw [e]
    linarith [norm_add_le (y-z) (t • k)]
  refine ⟨min a b/2, half_pos (lt_min a0 b0), fun y hy k hk => ?_⟩
  refine line_bound (fun t ht => ha _ (inside (min_le_left _ _) hy hk ht)) fun t ht => ?_
  have y0 : y ∈ ball z b := by
    simpa using inside (min_le_right a b) hy hk (left_mem_Icc.mpr zero_le_one)
  have := hb (y+t • k, y) (by
    rw [← ball_prod_same]; exact ⟨inside (min_le_right _ _) hy hk ht, y0⟩)
  simp only [add_sub_cancel_left] at this
  have ap := (ContinuousLinearMap.le_opNorm _ k).trans
    (mul_le_mul_of_nonneg_right this (norm_nonneg k))
  rw [sub_apply, sub_apply, map_smul, smul_apply, smul_eq_mul, Real.norm_eq_abs] at ap
  refine ap.trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  have : t*(ε*‖k‖^2) ≤ 1*(ε*‖k‖^2) := mul_le_mul_of_nonneg_right ht.2 (by positivity)
  nlinarith

end Taylor

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Laplacian along the complex line of `w`. -/
def lap (u : E → ℝ) (z w : E) : ℝ :=
  fderiv ℝ (fderiv ℝ u) z w w+fderiv ℝ (fderiv ℝ u) z (Complex.I • w) (Complex.I • w)

/-- The sum over the four points minus four times the centre. -/
def quad (u : E → ℝ) (z w : E) : ℝ :=
  u (z+w)+u (z-w)+u (z+Complex.I • w)+u (z-Complex.I • w)-4*u z

theorem norm_turn (w : E) : ‖Complex.I • w‖ = ‖w‖ := by rw [norm_smul, Complex.norm_I, one_mul]

theorem quad_near {f : E → ℝ} {z : E} (h : ContDiffAt ℝ 2 f z) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ ρ > 0, ∀ y ∈ ball z ρ, ∀ k, ‖k‖ < ρ → |quad f y k-lap f z k| ≤ ε*‖k‖^2 := by
  obtain ⟨ρ, ρ0, hρ⟩ := taylor₂ h (div_pos ε0 four_pos)
  refine ⟨ρ, ρ0, fun y hy k hk => ?_⟩
  have a₁ := hρ y hy k hk
  have a₂ := hρ y hy (-k) (by rwa [norm_neg])
  have a₃ := hρ y hy (Complex.I • k) (by rwa [norm_turn])
  have a₄ := hρ y hy (-(Complex.I • k)) (by rwa [norm_neg, norm_turn])
  simp only [map_neg, neg_apply, neg_neg, norm_neg, norm_turn, ← sub_eq_add_neg] at a₁ a₂ a₃ a₄
  rw [abs_le] at *
  unfold quad lap
  constructor <;> linarith [a₁.1, a₁.2, a₂.1, a₂.2, a₃.1, a₃.2, a₄.1, a₄.2]

/-- The four-point sum is not much below zero near `z`. -/
def LowAt (u : E → ℝ) (z : E) : Prop :=
  ∀ ε > 0, ∃ ρ > 0, ∀ y ∈ ball z ρ, ∀ k, ‖k‖ < ρ → -(ε*‖k‖^2) ≤ quad u y k

theorem LowAt.of_smooth {f : E → ℝ} {z : E} (h : ContDiffAt ℝ 2 f z) (l : ∀ w, 0 ≤ lap f z w) :
    LowAt f z := fun ε ε0 => by
  obtain ⟨ρ, ρ0, hρ⟩ := quad_near h ε0
  refine ⟨ρ, ρ0, fun y hy k hk => ?_⟩
  linarith [(abs_le.mp (hρ y hy k hk)).1, l k]

/-- The largest of finitely many functions. -/
theorem LowAt.sup {ι : Type*} [Finite ι] {h : ι → E → ℝ} {u : E → ℝ} {z : E}
    (l : ∀ i, LowAt (h i) z) (e : ∀ᶠ y in 𝓝 z, (∀ i, h i y ≤ u y) ∧ ∃ i, u y = h i y) :
    LowAt u z := fun ε ε0 => by
  choose ρ ρ0 hρ using fun i => l i ε ε0
  obtain ⟨a, a0, ha⟩ := Metric.eventually_nhds_iff_ball.mp e
  have ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, s < ρ i := eventually_all.mpr fun i =>
    nhdsWithin_le_nhds (Iio_mem_nhds (ρ0 i))
  obtain ⟨s, hs, s0⟩ := (ev.and self_mem_nhdsWithin).exists
  refine ⟨min s (a/2), lt_min s0 (half_pos a0), fun y hy k hk => ?_⟩
  have ya : y ∈ ball z (a/2) := ball_subset_ball (min_le_right _ _) hy
  have ka := hk.trans_le (min_le_right _ _)
  obtain ⟨i, hi⟩ := (ha y (ball_subset_ball (by linarith) ya)).2
  have low := hρ i y (ball_subset_ball ((min_le_left _ _).trans (hs i).le) hy) k
    (hk.trans_le ((min_le_left _ _).trans (hs i).le))
  have up {q : E} (hq : ‖q‖ = ‖k‖) : h i (y+q) ≤ u (y+q) := by
    refine (ha _ ?_).1 i
    rw [mem_ball_iff_norm] at ya ⊢
    have : y+q-z = (y-z)+q := by abel
    rw [this]
    linarith [norm_add_le (y-z) q]
  have u₁ := up (q := k) rfl
  have u₂ := up (q := -k) (norm_neg k)
  have u₃ := up (q := Complex.I • k) (norm_turn k)
  have u₄ := up (q := -(Complex.I • k)) (by rw [norm_neg, norm_turn])
  simp only [← sub_eq_add_neg] at u₂ u₄
  unfold quad at low ⊢
  linarith

theorem LowAt.congr {u v : E → ℝ} {z : E} (l : LowAt u z) (e : u =ᶠ[𝓝 z] v) : LowAt v z :=
  LowAt.sup (ι := Unit) (h := fun _ => u) (fun _ => l) (e.mono fun _ hy =>
    ⟨fun _ => hy.le, (), hy.symm⟩)

open LeanK6.PeriodMaps.Harmonic.Elliptic (hess hess_comp two_finite) in
/-- The Laplacian along a complex line under a holomorphic map. -/
theorem lap_comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {u : F → ℝ} {φ : E → F} {z : E}
    (hu : ContDiffAt ℝ 2 u (φ z)) (hφ : ContDiffAt ℂ 2 φ z) (w : E) :
    lap (u ∘ φ) z w = lap u (φ z) (fderiv ℂ φ z w) := by
  have near : fderiv ℝ φ =ᶠ[𝓝 z] fun y => (fderiv ℂ φ y).restrictScalars ℝ := by
    filter_upwards [hφ.eventually (by norm_num)] with y hy
    exact (hy.differentiableAt (by simp)).fderiv_restrictScalars ℝ
  have second (v w : E) : hess φ z v w = fderiv ℂ (fderiv ℂ φ) z v w := by
    have d : HasFDerivAt (fderiv ℂ φ) (fderiv ℂ (fderiv ℂ φ) z) z :=
      ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    have e := ((ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ).hasFDerivAt.comp z
      (d.restrictScalars ℝ)).fderiv
    rw [hess, near.fderiv_eq]
    exact congrArg (fun T : E →L[ℝ] E →L[ℝ] F => T v w) e
  have first (v : E) : fderiv ℝ φ z v = fderiv ℂ φ z v := by rw [near.self_of_nhds]; rfl
  have r := hφ.restrict_scalars ℝ
  have a := hess_comp hu r w w
  have b := hess_comp hu r (Complex.I • w) (Complex.I • w)
  rw [second, first] at a b
  have turn : fderiv ℂ (fderiv ℂ φ) z (Complex.I • w) (Complex.I • w) =
      -fderiv ℂ (fderiv ℂ φ) z w w := by
    rw [map_smul, map_smul, smul_apply, smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [turn, map_neg, (fderiv ℂ φ z).map_smul] at b
  change hess (u ∘ φ) z w w+hess (u ∘ φ) z (Complex.I • w) (Complex.I • w) = _
  rw [a, b]
  change _ = hess u (φ z) _ _+hess u (φ z) _ _
  ring

/-- The real part of a holomorphic function has vanishing Laplacian. -/
theorem lap_re {g : E → ℂ} {z : E} (h : ContDiffAt ℂ 2 g z) (c : ℝ) :
    ContDiffAt ℝ 2 (fun y => (g y).re+c) z ∧ ∀ w, lap (fun y => (g y).re+c) z w = 0 := by
  have s : ContDiff ℝ 2 (fun y : ℂ => y.re+c) := Complex.reCLM.contDiff.add contDiff_const
  refine ⟨s.contDiffAt.comp z (h.restrict_scalars ℝ), fun w => ?_⟩
  have := lap_comp (u := fun y : ℂ => y.re+c) s.contDiffAt h w
  have e : fderiv ℝ (fderiv ℝ fun y : ℂ => y.re+c) = 0 := by
    have : (fderiv ℝ fun y : ℂ => y.re+c) = fun _ => Complex.reCLM := by
      funext y
      exact (Complex.reCLM.hasFDerivAt.add_const c).fderiv
    rw [this]; funext y; exact fderiv_const_apply _
  refine this.trans ?_
  simp only [lap, e, Pi.zero_apply, _root_.zero_apply, add_zero]

section Weak
variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem lap_continuous {φ : E → ℝ} (sφ : ContDiff ℝ ∞ φ) (w : E) : Continuous fun z => lap φ z w := by
  have : ContDiff ℝ ∞ (fderiv ℝ φ) := sφ.fderiv_right (by simp)
  have : Continuous (fderiv ℝ (fderiv ℝ φ)) := this.continuous_fderiv (by simp)
  unfold lap; fun_prop

theorem lap_support {φ : E → ℝ} (cφ : HasCompactSupport φ) (w : E) :
    HasCompactSupport fun z => lap φ z w := by
  have : HasCompactSupport (fderiv ℝ (fderiv ℝ φ)) := (cφ.fderiv ℝ).fderiv ℝ
  refine this.mono fun z hz => ?_
  contrapose hz
  rw [Function.notMem_support] at hz ⊢
  simp only [lap, hz, _root_.zero_apply, add_zero]

theorem quad_bound {φ : E → ℝ} (sφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ) :
    ∃ C, 0 ≤ C ∧ ∀ z k, |quad φ z k| ≤ C*‖k‖^2 := by
  have s : ContDiff ℝ ∞ (fderiv ℝ φ) := sφ.fderiv_right (by simp)
  obtain ⟨C, hC⟩ := s.lipschitzWith_of_hasCompactSupport (cφ.fderiv ℝ) (by simp)
  have one (z k : E) : |φ (z+k)-φ z-fderiv ℝ φ z k| ≤ C*‖k‖^2 := by
    have := line_bound (f := φ) (y := z) (k := k) (c := 0) (B := C*‖k‖^2)
      (fun t _ => (sφ.differentiable (by simp)).differentiableAt) fun t ht => ?_
    · simpa using this
    rw [mul_zero, sub_zero, ← sub_apply, ← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ k).trans ?_
    have := hC.dist_le_mul (z+t • k) z
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1] at this
    have b : t*‖k‖ ≤ ‖k‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
    calc _ ≤ C*(t*‖k‖)*‖k‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ ≤ C*‖k‖*‖k‖ := by gcongr
      _ = _ := by ring
  refine ⟨4*C, by positivity, fun z k => ?_⟩
  have a₁ := one z k
  have a₂ := one z (-k)
  have a₃ := one z (Complex.I • k)
  have a₄ := one z (-(Complex.I • k))
  simp only [map_neg, norm_neg, norm_turn, ← sub_eq_add_neg] at a₁ a₂ a₃ a₄
  rw [abs_le] at *
  unfold quad
  constructor <;> linarith [a₁.1, a₁.2, a₂.1, a₂.2, a₃.1, a₃.2, a₄.1, a₄.2]

theorem integral_five (k : E) {f : E → E → ℝ} (i : ∀ q, Integrable (f q) μ) {g : E → ℝ}
    (e : ∀ z, g z = f k z+f (-k) z+f (Complex.I • k) z+f (-(Complex.I • k)) z-4*f 0 z) :
    ∫ z, g z ∂μ = ∫ z, f k z ∂μ+∫ z, f (-k) z ∂μ+∫ z, f (Complex.I • k) z ∂μ+
      ∫ z, f (-(Complex.I • k)) z ∂μ-4*∫ z, f 0 z ∂μ := by
  have i₂ := (i k).add (i (-k))
  have i₃ := i₂.add (i (Complex.I • k))
  have i₄ := i₃.add (i (-(Complex.I • k)))
  rw [integral_congr_ae (Eventually.of_forall e)]
  rw [← integral_const_mul, ← integral_add (i _) (i _)]
  refine (integral_sub i₄ ((i 0).const_mul 4)).trans ?_
  refine congrArg (· - _) ((integral_add i₃ (i _)).trans (congrArg (· + _) ?_))
  exact integral_add i₂ (i _)

/-- The four-point sum moves to the other factor. -/
theorem quad_swap {u φ : E → ℝ} (cu : Continuous u) (sφ : Continuous φ) (cφ : HasCompactSupport φ) (k : E) :
    ∫ z, u z*quad φ z k ∂μ = ∫ z, φ z*quad u z k ∂μ := by
  have int (q : E) : Integrable (fun z => u z*φ (z+q)) μ := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact (cφ.comp_homeomorph (Homeomorph.addRight q)).mul_left
  have int' (q : E) : Integrable (fun z => φ z*u (z+q)) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) cφ.mul_right
  have move (q : E) : ∫ z, u z*φ (z+q) ∂μ = ∫ z, φ z*u (z+ -q) ∂μ := by
    rw [← integral_sub_right_eq_self (fun z => u z*φ (z+q)) q]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [sub_add_cancel, ← sub_eq_add_neg]; ring
  have l := integral_five μ k (f := fun q z => u z*φ (z+q)) int (g := fun z => u z*quad φ z k) fun z => by
    simp only [quad, add_zero, ← sub_eq_add_neg]; ring
  have r := integral_five μ k (f := fun q z => φ z*u (z+q)) int' (g := fun z => φ z*quad u z k) fun z => by
    simp only [quad, add_zero, ← sub_eq_add_neg]; ring
  rw [l, r]
  simp only [move, neg_neg, neg_zero]; ring

/-- The scale used for the four-point sums. -/
def step (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_le (n : ℕ) : step n ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem step_lim (c : ℝ) : Tendsto (fun n => step n*c) atTop (𝓝 0) := by
  have : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa [step] using this.mul_const c

theorem norm_step (n : ℕ) (w : E) : ‖(step n : ℝ) • w‖ = step n*‖w‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (step_pos n)]

/-- The four-point sums compute the Laplacian of a function of class `C²`. -/
theorem quad_tendsto_at {f : E → ℝ} {z : E} (sm : ContDiffAt ℝ 2 f z) (w : E) :
    Tendsto (fun n => (step n^2)⁻¹*quad f z (step n • w)) atTop (𝓝 (lap f z w)) := by
  rw [Metric.tendsto_atTop]
  intro ε ε0
  obtain ⟨ρ, ρ0, hρ⟩ := quad_near sm (ε := ε/(2*(‖w‖^2+1))) (by positivity)
  obtain ⟨n₀, hn⟩ := eventually_atTop.mp ((step_lim ‖w‖).eventually (Iio_mem_nhds ρ0))
  refine ⟨n₀, fun n hn₀ => ?_⟩
  have b := hρ z (mem_ball_self ρ0) (step n • w) (by rw [norm_step]; exact hn n hn₀)
  have sc : lap f z ((step n : ℝ) • w) = step n^2*lap f z w := by
    simp only [lap, smul_comm Complex.I (step n) w, map_smul, smul_apply, smul_eq_mul]; ring
  have p : 0 < step n^2 := pow_pos (step_pos n) 2
  rw [sc, norm_step] at b
  rw [dist_eq_norm, Real.norm_eq_abs]
  have e : (step n^2)⁻¹*quad f z (step n • w)-lap f z w =
      (step n^2)⁻¹*(quad f z (step n • w)-step n^2*lap f z w) := by
    rw [mul_sub, inv_mul_cancel_left₀ p.ne']
  rw [e, abs_mul, abs_of_pos (inv_pos.mpr p), inv_mul_lt_iff₀ p]
  refine b.trans_lt ?_
  have k : ε/(2*(‖w‖^2+1))*‖w‖^2 < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖w‖]
  calc _ = step n^2*(ε/(2*(‖w‖^2+1))*‖w‖^2) := by ring
    _ < _ := mul_lt_mul_of_pos_left k p

/-- The same under the integral. -/
theorem quad_tendsto {u φ : E → ℝ} (cu : Continuous u) (sφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ)
    (w : E) : Tendsto (fun n => ∫ z, u z*((step n^2)⁻¹*quad φ z (step n • w)) ∂μ) atTop
      (𝓝 (∫ z, u z*lap φ z w ∂μ)) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨C, C0, hC⟩ := quad_bound sφ cφ
  let K := cthickening ‖w‖ (tsupport φ)
  have cK : IsCompact K := cφ.isCompact.cthickening
  have off (n) (z) (hz : z ∉ K) : quad φ z (step n • w) = 0 := by
    have far {q : E} (hq : ‖q‖ ≤ ‖w‖) : φ (z+q) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun m => hz ?_
      refine mem_cthickening_of_dist_le z (z+q) _ _ m ?_
      rwa [dist_eq_norm, sub_add_cancel_left, norm_neg]
    have small : ‖(step n : ℝ) • w‖ ≤ ‖w‖ := by
      rw [norm_step]; exact mul_le_of_le_one_left (norm_nonneg _) (step_le n)
    have f₀ := far (q := 0) (by simp)
    have f₁ := far small
    have f₂ := far (q := -((step n : ℝ) • w)) (by rwa [norm_neg])
    have f₃ := far (q := Complex.I • (step n : ℝ) • w) (by rwa [norm_turn])
    have f₄ := far (q := -(Complex.I • (step n : ℝ) • w)) (by rwa [norm_neg, norm_turn])
    simp only [← sub_eq_add_neg, add_zero] at f₀ f₂ f₄
    simp only [quad, f₀, f₁, f₂, f₃, f₄, add_zero, mul_zero, sub_zero]
  refine tendsto_integral_of_dominated_convergence (K.indicator fun z => |u z| * (C*‖w‖^2))
    (fun n => ?_) ?_ (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · have := sφ.continuous
    refine Continuous.aestronglyMeasurable ?_
    unfold quad; fun_prop
  · rw [integrable_indicator_iff cK.measurableSet]
    exact ContinuousOn.integrableOn_compact cK (by fun_prop)
  · by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, norm_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have p : 0 < step n^2 := pow_pos (step_pos n) 2
      rw [norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos p, inv_mul_le_iff₀ p]
      have := hC z (step n • w)
      rw [norm_step] at this
      linarith
    · rw [indicator_of_notMem hz, off n z hz, mul_zero, mul_zero, norm_zero]
  · exact (quad_tendsto_at (sφ.contDiffAt.of_le (by norm_cast)) w).const_mul _

/-- The weak inequality away from the singular set. -/
theorem LowAt.weak {u φ : E → ℝ} (cu : Continuous u) (sφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ)
    (φ0 : ∀ z, 0 ≤ φ z) (h : ∀ z ∈ tsupport φ, LowAt u z) (w : E) : 0 ≤ ∫ z, u z*lap φ z w ∂μ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  -- the estimate is uniform on the support
  have unif (ε : ℝ) (ε0 : 0 < ε) : ∃ ρ > 0, ∀ y ∈ tsupport φ, ∀ k, ‖k‖ < ρ → -(ε*‖k‖^2) ≤ quad u y k := by
    refine cφ.isCompact.induction_on (p := fun s => ∃ ρ > 0, ∀ y ∈ s, ∀ k, ‖k‖ < ρ →
      -(ε*‖k‖^2) ≤ quad u y k) ⟨1, one_pos, fun y hy => absurd hy (notMem_empty y)⟩ ?_ ?_ ?_
    · rintro s t st ⟨ρ, ρ0, hρ⟩
      exact ⟨ρ, ρ0, fun y hy => hρ y (st hy)⟩
    · rintro s t ⟨ρ, ρ0, hρ⟩ ⟨τ, τ0, hτ⟩
      refine ⟨min ρ τ, lt_min ρ0 τ0, fun y hy k hk => ?_⟩
      exact hy.elim (fun hy => hρ y hy k (hk.trans_le (min_le_left _ _)))
        fun hy => hτ y hy k (hk.trans_le (min_le_right _ _))
    · intro z hz
      obtain ⟨ρ, ρ0, hρ⟩ := h z hz ε ε0
      exact ⟨ball z ρ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z ρ0), ρ, ρ0, hρ⟩
  have lim := quad_tendsto μ cu sφ cφ w
  -- every bound from below passes to the limit
  refine le_of_forall_pos_lt_add fun η η0 => ?_
  have i0 : 0 ≤ ∫ z, φ z ∂μ := integral_nonneg φ0
  let ε := η/(2*((‖w‖^2+1)*(∫ z, φ z ∂μ+1)))
  have ε0 : 0 < ε := by positivity
  obtain ⟨ρ, ρ0, hρ⟩ := unif ε ε0
  have ev : ∀ᶠ n in atTop, -(ε*‖w‖^2*∫ z, φ z ∂μ) ≤ ∫ z, u z*((step n^2)⁻¹*quad φ z (step n • w)) ∂μ := by
    filter_upwards [(step_lim ‖w‖).eventually (Iio_mem_nhds ρ0)] with n hn
    have p : 0 < step n^2 := pow_pos (step_pos n) 2
    have e : ∫ z, u z*((step n^2)⁻¹*quad φ z (step n • w)) ∂μ = (step n^2)⁻¹*∫ z, φ z*quad u z (step n • w) ∂μ := by
      rw [← quad_swap μ cu sφ.continuous cφ, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      ring
    rw [e, ← integral_const_mul, ← integral_const_mul, ← integral_neg]
    have cs := sφ.continuous
    refine integral_mono ((cs.integrable_of_hasCompactSupport cφ).const_mul _).neg ?_ fun z => ?_
    · refine (Continuous.integrable_of_hasCompactSupport ?_ cφ.mul_right).const_mul _
      unfold quad; fun_prop
    · change -(ε*‖w‖^2*φ z) ≤ (step n^2)⁻¹*(φ z*quad u z (step n • w))
      by_cases hz : z ∈ tsupport φ
      · have := hρ z hz (step n • w) (by rw [norm_step]; exact hn)
        rw [norm_step] at this
        have m := mul_le_mul_of_nonneg_left this (φ0 z)
        rw [le_inv_mul_iff₀ p]
        linarith
      · rw [image_eq_zero_of_notMem_tsupport hz]; simp
  have := ge_of_tendsto lim ev
  have small : ε*‖w‖^2*∫ z, φ z ∂μ < η := by
    have : ε*((‖w‖^2+1)*(∫ z, φ z ∂μ+1)) = η/2 := by simp only [ε]; field_simp
    nlinarith [mul_nonneg ε0.le i0, mul_nonneg ε0.le (sq_nonneg ‖w‖), mul_nonneg (mul_nonneg ε0.le (sq_nonneg ‖w‖)) i0]
  linarith
end Weak
end HarmonicMaps
