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

public import LeanK6.SphereIntegrality.HarmonicMaps.Viscous
public import LeanK6.SphereIntegrality.HarmonicMaps.Slab
public import LeanK6.Rigidity.HarmonicForms.Twice
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Subsolutions in the weak sense

A convex function of a harmonic map has a nonnegative integral against the
image of every nonnegative test function under the operator. With the radial
kernel `bump` and its potential `pot`, the derivative of the average at the
scale `s` is the integral against the Laplacian of the potential. So the
averages are almost increasing (`weak_mean`). -/
noncomputable section
namespace HarmonicMaps
open MeasureTheory Filter Topology Metric Set Module
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped RealInnerProductSpace ContDiff

/-! ## The profile -/
/-- A smooth decreasing function which vanishes from `1/4` on. -/
def prof (t : ℝ) : ℝ := Real.smoothTransition (1-4*t)

theorem prof_smooth : ContDiff ℝ ∞ prof := Real.smoothTransition.contDiff.comp (by fun_prop)

theorem prof_anti : Antitone prof := fun _ _ h => Real.smoothTransition.monotone (by linarith)

theorem prof_zero {t : ℝ} (h : 1/4 ≤ t) : prof t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

def prof₁ : ℝ → ℝ := deriv prof
def prof₂ : ℝ → ℝ := deriv prof₁

theorem prof₁_smooth : ContDiff ℝ ∞ prof₁ := (contDiff_infty_iff_deriv.mp prof_smooth).2
theorem prof₂_smooth : ContDiff ℝ ∞ prof₂ := (contDiff_infty_iff_deriv.mp prof₁_smooth).2

theorem prof_deriv (t : ℝ) : HasDerivAt prof (prof₁ t) t :=
  (prof_smooth.differentiable (by simp) t).hasDerivAt
theorem prof₁_deriv (t : ℝ) : HasDerivAt prof₁ (prof₂ t) t :=
  (prof₁_smooth.differentiable (by simp) t).hasDerivAt

theorem prof₁_nonpos (t : ℝ) : prof₁ t ≤ 0 := prof_anti.deriv_nonpos

theorem deriv_zero {g : ℝ → ℝ} {a : ℝ} (h : ∀ t, a ≤ t → g t = 0) (cg : Continuous (deriv g)) {t : ℝ}
    (ht : a ≤ t) : deriv g t = 0 := by
  have op : ∀ t ∈ Ioi a, deriv g t = 0 := fun t ht => by
    have : g =ᶠ[𝓝 t] fun _ => 0 := (isOpen_Ioi.mem_nhds ht) |> fun m => mem_of_superset m fun s hs => h s (le_of_lt hs)
    rw [this.deriv_eq, deriv_const]
  have cl : IsClosed {t | deriv g t = 0} := isClosed_eq cg continuous_const
  have := cl.closure_subset_iff.mpr op
  rw [closure_Ioi] at this
  exact this ht

theorem prof₁_zero {t : ℝ} (h : 1/4 ≤ t) : prof₁ t = 0 :=
  deriv_zero (fun _ => prof_zero) prof₁_smooth.continuous h
theorem prof₂_zero {t : ℝ} (h : 1/4 ≤ t) : prof₂ t = 0 :=
  deriv_zero (fun _ => prof₁_zero) prof₂_smooth.continuous h

section Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem half_ball {y : E} (h : 1/2 ≤ ‖y‖) : 1/4 ≤ ‖y‖^2 := by nlinarith

theorem sq_deriv (y : E) : HasFDerivAt (fun y : E => ‖y‖^2) ((2 : ℝ) • dot E y) y := by
  have := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  rwa [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat] at this

theorem radial_one {g g' : ℝ → ℝ} (h : ∀ t, HasDerivAt g (g' t) t) (y : E) :
    HasFDerivAt (fun y : E => g (‖y‖^2)) ((2*g' (‖y‖^2)) • dot E y) y := by
  have := (h (‖y‖^2)).comp_hasFDerivAt y (sq_deriv y)
  rw [smul_smul, mul_comm] at this
  exact this

theorem radial_two {g' g'' : ℝ → ℝ} (h : ∀ t, HasDerivAt g' (g'' t) t) (y : E) :
    HasFDerivAt (fun y : E => (2*g' (‖y‖^2)) • dot E y)
      ((2*g' (‖y‖^2)) • dot E+(4*g'' (‖y‖^2)) • (dot E y).smulRight (dot E y)) y := by
  have h₁ := (radial_one h y).const_mul 2
  have h₂ : HasFDerivAt (fun y : E => dot E y) (dot E) y := (dot E).hasFDerivAt
  have := h₁.smul h₂
  convert this using 1
  ext v w
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- The second derivative of a radial potential after an affine change of the variable. -/
theorem radial_hess {g g' g'' : ℝ → ℝ} (h : ∀ t, HasDerivAt g (g' t) t) (h' : ∀ t, HasDerivAt g' (g'' t) t)
    (A : E →L[ℝ] E) (x z v : E) : hess (fun z => g (‖A (z-x)‖^2)) z v v =
      2*g' (‖A (z-x)‖^2)*‖A v‖^2+4*g'' (‖A (z-x)‖^2)*⟪A (z-x), A v⟫^2 := by
  have a (z : E) : HasFDerivAt (fun z => A (z-x)) A z := A.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)
  have h₁ : fderiv ℝ (fun z => g (‖A (z-x)‖^2)) = fun z => ((2*g' (‖A (z-x)‖^2)) • dot E (A (z-x))).comp A :=
    funext fun z => (HasFDerivAt.comp (g := fun y : E => g (‖y‖^2)) z (radial_one h (A (z-x))) (a z)).fderiv
  have h₂ := ((ContinuousLinearMap.compL ℝ E E ℝ).flip A).hasFDerivAt.comp z ((radial_two h' (A (z-x))).comp z (a z))
  have h₃ : (fun z => ((2*g' (‖A (z-x)‖^2)) • dot E (A (z-x))).comp A) =
      (⇑((ContinuousLinearMap.compL ℝ E E ℝ).flip A) ∘ (fun y : E => (2*g' (‖y‖^2)) • dot E y) ∘ fun z => A (z-x)) :=
    funext fun z => rfl
  rw [hess, h₁, h₃, h₂.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, dot_apply,
    real_inner_self_eq_norm_sq]
  ring

/-- The Hessian of the potential. -/
def hb (y v : E) : ℝ := 2*prof₁ (‖y‖^2)*‖v‖^2+4*prof₂ (‖y‖^2)*⟪y, v⟫^2

theorem hb_zero {y : E} (h : 1/2 ≤ ‖y‖) (v : E) : hb y v = 0 := by
  rw [hb, prof₁_zero (half_ball h), prof₂_zero (half_ball h)]; ring

theorem hb_cont {X : Type*} [TopologicalSpace X] {f g : X → E} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => hb (f x) (g x) := by
  have := prof₁_smooth.continuous
  have := prof₂_smooth.continuous
  unfold hb
  fun_prop

theorem hb_smul (y v : E) (s : ℝ) : hb y (s • v) = s^2*hb y v := by
  simp only [hb, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right]; ring

/-- A small change of the direction and a small weight change the Hessian little. -/
theorem hb_near : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (y v v' : E)
    (ε q : ℝ), ‖v‖ = 1 → ε ≤ 1 → ‖v'-v‖ ≤ ε → |q-1| ≤ ε → |hb y v' * q-hb y v| ≤ C*ε := by
  have bd {g : ℝ → ℝ} (cg : Continuous g) (h : ∀ t, 1/4 ≤ t → g t = 0) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t, 0 ≤ t → |g t| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1/4)).exists_bound_of_continuousOn cg.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun t t0 => ?_⟩
    rcases le_total (1/4) t with h' | h'
    · rw [h t h', abs_zero]; exact le_max_right _ _
    · exact (hM t ⟨t0, h'⟩).trans (le_max_left _ _)
  obtain ⟨M₁, M₁0, h₁⟩ := bd prof₁_smooth.continuous fun _ => prof₁_zero
  obtain ⟨M₂, M₂0, h₂⟩ := bd prof₂_smooth.continuous fun _ => prof₂_zero
  refine ⟨2*M₁*7+4*M₂*7, by positivity, fun E _ _ y v v' ε q n ε1 hv hq => ?_⟩
  have ε0 : 0 ≤ ε := (norm_nonneg _).trans hv
  rcases le_total (1/2) ‖y‖ with hy | hy
  · rw [hb_zero hy, hb_zero hy, zero_mul, sub_zero, abs_zero]; positivity
  -- a quadratic quantity
  have key {a a' : ℝ} (ha : |a| ≤ 1) (h : |a'-a| ≤ ε) : |a'^2*q-a^2| ≤ 7*ε := by
    have e : a'^2*q-a^2 = a'^2*(q-1)+(a'-a)*(a'+a) := by ring
    have t₁ : |a'| ≤ 1+ε := by
      calc |a'| = |a+(a'-a)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by linarith
    have t₂ : a'^2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg a']
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a')]
    have t₃ : |a'+a| ≤ 3 := (abs_add_le _ _).trans (by linarith)
    have := mul_le_mul t₂ hq (abs_nonneg _) (by norm_num)
    have := mul_le_mul h t₃ (abs_nonneg _) ε0
    linarith
  have k₁ := key (a := ‖v‖) (a' := ‖v'‖) (by rw [n, abs_one]) ((abs_norm_sub_norm_le _ _).trans hv)
  have k₂ := key (a := ⟪y, v⟫) (a' := ⟪y, v'⟫)
    ((abs_real_inner_le_norm _ _).trans (by rw [n]; linarith)) (by
      rw [← inner_sub_right]
      refine (abs_real_inner_le_norm _ _).trans ?_
      nlinarith [norm_nonneg (v'-v), norm_nonneg y])
  have e : hb y v' * q-hb y v = 2*prof₁ (‖y‖^2)*(‖v'‖^2*q-‖v‖^2)+4*prof₂ (‖y‖^2)*(⟪y, v'⟫^2*q-⟪y, v⟫^2) := by
    simp only [hb]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have a₁ := mul_le_mul (mul_le_mul_of_nonneg_left (h₁ _ (sq_nonneg ‖y‖)) (by norm_num : (0 : ℝ) ≤ 2)) k₁
    (abs_nonneg _) (by positivity)
  have a₂ := mul_le_mul (mul_le_mul_of_nonneg_left (h₂ _ (sq_nonneg ‖y‖)) (by norm_num : (0 : ℝ) ≤ 4)) k₂
    (abs_nonneg _) (by positivity)
  linarith

/-- The kernel before normalization. -/
def bump (y : E) : ℝ := -2*prof₁ (‖y‖^2)

theorem bump_nonneg (y : E) : 0 ≤ bump y := by have := prof₁_nonpos (‖y‖^2); unfold bump; linarith
theorem bump_zero {y : E} (h : 1/2 ≤ ‖y‖) : bump y = 0 := by rw [bump, prof₁_zero (half_ball h), mul_zero]
theorem bump_smooth : ContDiff ℝ ∞ (bump (E := E)) :=
  contDiff_const.mul (prof₁_smooth.comp (contDiff_norm_sq ℝ))

variable {κ : Type*} [Fintype κ]

/-- The kernel at the scale `s` changes by the Laplacian of the potential. -/
theorem bump_scale (b : OrthonormalBasis κ ℝ E) (y : E) {s : ℝ} (s0 : 0 < s) :
    HasDerivAt (fun s : ℝ => (s^Fintype.card κ)⁻¹*bump (s⁻¹ • y))
      ((s^(Fintype.card κ+1))⁻¹*∑ k, hb (s⁻¹ • y) (b k)) s := by
  let N := Fintype.card κ
  have e (s : ℝ) : bump (s⁻¹ • y) = -2*prof₁ ((s⁻¹)^2*‖y‖^2) := by
    rw [bump, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have d₁ : HasDerivAt (fun s : ℝ => (s⁻¹)^2*‖y‖^2) (-2*(s⁻¹)^3*‖y‖^2) s := by
    have := ((hasDerivAt_inv s0.ne').pow 2).mul_const (‖y‖^2)
    convert this using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
  have d₂ := ((prof₁_deriv ((s⁻¹)^2*‖y‖^2)).comp s d₁).const_mul (-2)
  have d₃ : HasDerivAt (fun s : ℝ => (s^N)⁻¹) (-N*(s^(N+1))⁻¹) s := by
    have := (hasDerivAt_pow N s).inv (pow_ne_zero _ s0.ne')
    convert this using 1
    rcases N.eq_zero_or_pos with z | pos
    · simp [z]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      rw [hm]; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; field_simp; ring
  have d := d₃.mul d₂
  simp only [e]
  refine d.congr_deriv (Eq.symm ?_)
  have parseval : ∑ k, ⟪s⁻¹ • y, b k⟫^2 = (s⁻¹)^2*‖y‖^2 := by
    have := b.sum_sq_norm_inner_left (s⁻¹ • y)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
  have n₁ (k : κ) : ‖b k‖ = 1 := b.orthonormal.1 k
  have n₂ : ‖s⁻¹ • y‖^2 = (s⁻¹)^2*‖y‖^2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [hb, n₁, n₂, one_pow, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, parseval]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change _ = -(N : ℝ)*(s^(N+1))⁻¹*(-2*prof₁ (s⁻¹^2*‖y‖^2))+(s^N)⁻¹*(-2*(prof₂ (s⁻¹^2*‖y‖^2)*(-2*s⁻¹^3*‖y‖^2)))
  change (s^(N+1))⁻¹*(2*((N : ℝ)*prof₁ (s⁻¹^2*‖y‖^2))+4*prof₂ (s⁻¹^2*‖y‖^2)*(s⁻¹^2*‖y‖^2)) = _
  field_simp
  ring
end Radial

section Mean
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {κ : Type} [Fintype κ] (b : OrthonormalBasis κ ℝ E)

/-- The integral against the image of nonnegative test functions is nonnegative.
The columns of `σ` are a frame of the operator, `w` is a density. -/
def WeakSub (σ : E → E →L[ℝ] E) (w : E → ℝ) (U : Set E) (f : E → ℝ) : Prop :=
  ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U → (∀ z, 0 ≤ ψ z) →
    0 ≤ ∫ z, f z*((∑ k, hess ψ z (σ z (b k)) (σ z (b k)))*w z) ∂μ

theorem bump_mass : 0 < ∫ y : E, bump y ∂μ ∨ Subsingleton E := by
  rcases subsingleton_or_nontrivial E with h | h
  · exact Or.inr h
  left
  have cs : HasCompactSupport (bump (E := E)) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E) (1/2)) fun y hy => bump_zero (by
      rw [mem_closedBall_zero_iff, not_le] at hy; exact hy.le)
  refine (integral_pos_iff_support_of_nonneg bump_nonneg
    (bump_smooth.continuous.integrable_of_hasCompactSupport cs)).mpr ?_
  refine bump_smooth.continuous.isOpen_support.measure_pos μ ?_
  -- the profile is not constant
  by_contra no
  rw [not_nonempty_iff_eq_empty, Function.support_eq_empty_iff] at no
  have z (t : ℝ) (t0 : 0 ≤ t) : prof₁ t = 0 := by
    obtain ⟨y, hy⟩ := exists_norm_eq E (Real.sqrt_nonneg t)
    have := congrFun no y
    rw [bump, hy, Real.sq_sqrt t0, Pi.zero_apply] at this
    linarith
  have c : ∀ t ∈ Icc (0 : ℝ) (1/4), prof t = prof 0 := by
    refine constant_of_derivWithin_zero (prof_smooth.differentiable (by simp)).differentiableOn fun t ht => ?_
    rw [(prof_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) t ⟨ht.1, ht.2.le⟩)]
    exact z t ht.1
  have := c (1/4) ⟨by norm_num, le_rfl⟩
  rw [prof_zero le_rfl, prof] at this
  simp at this

theorem integral_linear (τ : E →L[ℝ] E) (h : LinearMap.det τ.toLinearMap ≠ 0) (g : E → ℝ) :
    ∫ y, g (τ y) ∂μ = |(LinearMap.det τ.toLinearMap)⁻¹| * ∫ y, g y ∂μ := by
  have m := Measure.map_linearMap_addHaar_eq_smul_addHaar μ h
  let e : E ≃L[ℝ] E := (LinearEquiv.ofIsUnitDet (v := finBasis ℝ E) (v' := finBasis ℝ E) (f := τ.toLinearMap) (by
    rw [LinearMap.det_toMatrix]; exact isUnit_iff_ne_zero.mpr h)).toContinuousLinearEquiv
  have t : MeasurableEmbedding τ := e.toHomeomorph.measurableEmbedding
  rw [← t.integral_map, show Measure.map τ μ = Measure.map τ.toLinearMap μ from rfl, m, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

/-- The derivative of the average in the scale. -/
theorem mean_deriv {g : E → ℝ} (cg : Continuous g) (τ : E →L[ℝ] E) {S : E →L[ℝ] E} (hS : ∀ y, S (τ y) = y)
    (nS : ‖S‖ ≤ 2) {s : ℝ} (s0 : 0 < s) :
    HasDerivAt (fun s : ℝ => ∫ y, g (s • y)*bump (τ y) ∂μ)
      ((s^(Fintype.card κ+1))⁻¹*∫ z, g z*∑ k, hb (s⁻¹ • τ z) (b k) ∂μ) s := by
  have fr : finrank ℝ E = Fintype.card κ := finrank_eq_card_basis b.toBasis
  have far {s : ℝ} (s0 : 0 < s) {z : E} (hz : s < ‖z‖) : 1/2 ≤ ‖s⁻¹ • τ z‖ := by
    have h : ‖z‖ ≤ 2*‖τ z‖ := by
      calc ‖z‖ = ‖S (τ z)‖ := by rw [hS]
        _ ≤ ‖S‖*‖τ z‖ := S.le_opNorm _
        _ ≤ _ := mul_le_mul_of_nonneg_right nS (norm_nonneg _)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg s0.le, inv_mul_eq_div, le_div_iff₀ s0]
    linarith
  let F (s : ℝ) (z : E) : ℝ := g z*((s^Fintype.card κ)⁻¹*bump (s⁻¹ • τ z))
  let F' (s : ℝ) (z : E) : ℝ := g z*((s^(Fintype.card κ+1))⁻¹*∑ k, hb (s⁻¹ • τ z) (b k))
  have cF {s : ℝ} : Continuous (F s) := by
    have := (bump_smooth (E := E)).continuous
    simp only [F]; fun_prop
  have cF' {s : ℝ} : Continuous (F' s) := by
    have (k : κ) : Continuous fun z => hb (s⁻¹ • τ z) (b k) := hb_cont (by fun_prop) continuous_const
    simp only [F']; fun_prop
  have sF {s : ℝ} (s0 : 0 < s) : HasCompactSupport (F s) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E) s) fun z hz => by
      rw [mem_closedBall_zero_iff, not_le] at hz
      simp only [F, bump_zero (far s0 hz), mul_zero]
  -- the bound of the derivative
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, ∀ q ∈ Icc (s/2) (2*s) ×ˢ closedBall (0 : E) (2*s), ‖F' q.1 q.2‖ ≤ Q := by
    refine ((isCompact_Icc).prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn ?_
    have i : ContinuousOn (fun q : ℝ × E => q.1⁻¹) (Icc (s/2) (2*s) ×ˢ closedBall (0 : E) (2*s)) :=
      continuousOn_fst.inv₀ fun q hq => by have := hq.1.1; intro z; linarith
    have j : ContinuousOn (fun q : ℝ × E => (q.1^(Fintype.card κ+1))⁻¹)
        (Icc (s/2) (2*s) ×ˢ closedBall (0 : E) (2*s)) :=
      (continuousOn_fst.pow _).inv₀ fun q hq => pow_ne_zero _ (by have := hq.1.1; intro z; linarith)
    refine ContinuousOn.mul (cg.comp continuous_snd).continuousOn (j.mul (continuousOn_finsetSum _ fun k _ => ?_))
    have h : Continuous fun y : E => hb y (b k) := hb_cont continuous_id continuous_const
    exact h.comp_continuousOn (i.smul (τ.continuous.comp continuous_snd).continuousOn)
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F') (x₀ := s)
    (s := Ioo (s/2) (2*s)) (bound := (closedBall (0 : E) (2*s)).indicator fun _ => Q)
    (Ioo_mem_nhds (by linarith) (by linarith)) (.of_forall fun s => cF.aestronglyMeasurable)
    (cF.integrable_of_hasCompactSupport (sF s0)) cF'.aestronglyMeasurable (.of_forall fun z r hr => ?_)
    ((integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const measure_closedBall_lt_top.ne))
    (.of_forall fun z r hr => ?_)).2
  · have e₁ : (fun s : ℝ => ∫ y, g (s • y)*bump (τ y) ∂μ) =ᶠ[𝓝 s] fun s => ∫ z, F s z ∂μ := by
      filter_upwards [lt_mem_nhds s0] with r r0
      have := Measure.integral_comp_smul_of_nonneg μ (F r) r (hR := r0.le)
      have h : ∀ y, F r (r • y) = (r^Fintype.card κ)⁻¹*(g (r • y)*bump (τ y)) := fun y => by
        simp only [F, map_smul, inv_smul_smul₀ r0.ne']; ring
      simp only [h] at this
      rw [integral_const_mul, fr, smul_eq_mul] at this
      exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ r0.ne')) this
    refine (d.congr_of_eventuallyEq e₁).congr_deriv ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [F']; ring
  · by_cases hz : z ∈ closedBall (0 : E) (2*s)
    · rw [indicator_of_mem hz]
      exact hQ (r, z) ⟨⟨hr.1.le, hr.2.le⟩, hz⟩
    · rw [indicator_of_notMem hz]
      rw [mem_closedBall_zero_iff, not_le] at hz
      have r0 : 0 < r := by linarith [hr.1]
      have := far r0 (hr.2.trans hz)
      simp only [F', hb_zero this, Finset.sum_const_zero, mul_zero, norm_zero, le_refl]
  · exact (bump_scale b (τ z) (by linarith [hr.1])).const_mul (g z)

/-- The average of a weak subsolution is almost increasing in the scale. -/
theorem weak_mean : ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : E → E →L[ℝ] E) (w f : E → ℝ) (x : E) (τ : E →L[ℝ] E) (B δ t : ℝ),
    0 < t → 0 ≤ B → 0 ≤ δ → δ*t ≤ 1 → Continuous σ → Continuous w → Continuous f → 0 < w x →
    (∀ y, τ (σ x y) = y) → (∀ y, σ x (τ y) = y) → ‖σ x‖ ≤ 2 →
    (∀ z, ‖z-x‖ ≤ t → ‖τ.comp (σ z)-1‖ ≤ δ*‖z-x‖) → (∀ z, ‖z-x‖ ≤ t → |w z/w x-1| ≤ δ*‖z-x‖) →
    (∀ z, ‖z-x‖ ≤ t → |f z-f x| ≤ B*‖z-x‖) → WeakSub μ b σ w (closedBall x t) (fun _ => 1) →
    WeakSub μ b σ w (closedBall x t) (fun _ => -1) → WeakSub μ b σ w (closedBall x t) f →
    f x*∫ y, bump (τ y) ∂μ ≤ ∫ y, f (x+t • y)*bump (τ y) ∂μ+C*B*δ*t^2*∫ y, bump (τ y) ∂μ := by
  have fr : finrank ℝ E = Fintype.card κ := finrank_eq_card_basis b.toBasis
  obtain ⟨C₁, C₁0, hC₁⟩ := hb_near
  let N : ℝ := Fintype.card κ
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  let V := μ.real (closedBall (0 : E) (1/2))
  let m := ∫ y : E, bump y ∂μ
  have V0 : 0 ≤ V := measureReal_nonneg
  have m0 : 0 ≤ m := integral_nonneg bump_nonneg
  refine ⟨N*C₁*V/m, by positivity, ?_⟩
  intro σ w f x τ B δ t t0 B0 δ0 δt cσ cw cf wx l₁ l₂ nσ hσ hw hf one₁ one₂ weak
  rcases bump_mass μ (E := E) with mp | sub
  swap
  · have : ∀ y : E, bump y = 0 := fun y => by
      have : y = 0 := Subsingleton.elim _ _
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
      rw [this, bump, norm_zero, zero_pow two_ne_zero, h, mul_zero]
    simp [this]
  have dτ : LinearMap.det τ.toLinearMap ≠ 0 := by
    have : LinearMap.det τ.toLinearMap*LinearMap.det (σ x).toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have : τ.toLinearMap ∘ₗ (σ x).toLinearMap = LinearMap.id := LinearMap.ext l₁
      rw [this, LinearMap.det_id]
    exact left_ne_zero_of_mul_eq_one this
  let J := |(LinearMap.det τ.toLinearMap)⁻¹|
  have J0 : 0 ≤ J := abs_nonneg _
  have mass : ∫ y, bump (τ y) ∂μ = J*m := integral_linear μ τ dτ _
  -- the estimate of the integral against the Laplacian of the potential
  have lap {s : ℝ} (s0 : 0 < s) (st : s ≤ t) : -(N*C₁*V*J*(s^Fintype.card κ)*(B*s)*(δ*s)) ≤
      ∫ z, f (x+z)*∑ k, hb (s⁻¹ • τ z) (b k) ∂μ := by
    have sm := le_trans (mul_le_mul_of_nonneg_left st δ0) δt
    have far {z : E} (hz : s < ‖z‖) : 1/2 ≤ ‖s⁻¹ • τ z‖ := by
      have h : ‖z‖ ≤ 2*‖τ z‖ := by
        calc ‖z‖ = ‖σ x (τ z)‖ := by rw [l₂]
          _ ≤ ‖σ x‖*‖τ z‖ := (σ x).le_opNorm _
          _ ≤ _ := mul_le_mul_of_nonneg_right nσ (norm_nonneg _)
      rw [norm_smul, norm_inv, Real.norm_of_nonneg s0.le, inv_mul_eq_div, le_div_iff₀ s0]
      linarith
    let A : E →L[ℝ] E := s⁻¹ • τ
    let v (k : κ) (z : E) : E := τ (σ (x+z) (b k))
    let H (z : E) : ℝ := ∑ k, hb (s⁻¹ • τ z) (b k)
    let P (z : E) : ℝ := (∑ k, hb (s⁻¹ • τ z) (v k z))*w (x+z)
    have cH : Continuous H := continuous_finsetSum _ fun k _ => hb_cont (by fun_prop) continuous_const
    have cP : Continuous P := by
      refine (continuous_finsetSum _ fun k _ => hb_cont (by fun_prop) ?_).mul (cw.comp (by fun_prop))
      exact τ.continuous.comp ((cσ.comp (by fun_prop)).clm_apply continuous_const)
    have sH {z : E} (hz : z ∉ closedBall (0 : E) s) : H z = 0 := by
      rw [mem_closedBall_zero_iff, not_le] at hz
      simp only [H, hb_zero (far hz), Finset.sum_const_zero]
    have sP {z : E} (hz : z ∉ closedBall (0 : E) s) : P z = 0 := by
      rw [mem_closedBall_zero_iff, not_le] at hz
      simp only [P, hb_zero (far hz), Finset.sum_const_zero, zero_mul]
    have iH {g : E → ℝ} (cg : Continuous g) : Integrable (fun z => g z*H z) μ :=
      (cg.mul cH).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : E) s)
        fun z hz => by simp only [Pi.mul_apply, sH hz, mul_zero])
    have iP {g : E → ℝ} (cg : Continuous g) : Integrable (fun z => g z*P z) μ :=
      (cg.mul cP).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : E) s)
        fun z hz => by simp only [Pi.mul_apply, sP hz, mul_zero])
    -- the weak inequality for the potential
    have test {g : E → ℝ} (h : WeakSub μ b σ w (closedBall x t) g) : 0 ≤ ∫ z, g (x+z)*P z ∂μ := by
      let ψ (z : E) : ℝ := prof (‖A (z-x)‖^2)
      have z₀ (z : E) (hz : z ∉ closedBall x s) : ψ z = 0 := by
        rw [mem_closedBall_iff_norm, not_le] at hz
        exact prof_zero (half_ball (far hz))
      have h := h ψ (prof_smooth.comp ((contDiff_norm_sq ℝ).comp (A.contDiff.comp (contDiff_id.sub contDiff_const))))
        (HasCompactSupport.intro (isCompact_closedBall x s) z₀)
        ((closure_minimal (fun z hz => by
          by_contra no
          exact hz (z₀ z no)) isClosed_closedBall).trans (closedBall_subset_closedBall st))
        (fun z => Real.smoothTransition.nonneg _)
      rw [← integral_add_left_eq_self _ x] at h
      have e (z : E) : g (x+z)*((∑ k, hess ψ (x+z) (σ (x+z) (b k)) (σ (x+z) (b k)))*w (x+z)) =
          (s⁻¹)^2*(g (x+z)*P z) := by
        have h₁ (k : κ) : hess ψ (x+z) (σ (x+z) (b k)) (σ (x+z) (b k)) = (s⁻¹)^2*hb (s⁻¹ • τ z) (v k z) := by
          rw [← hb_smul]
          have := radial_hess prof_deriv prof₁_deriv A x (x+z) (σ (x+z) (b k))
          rw [add_sub_cancel_left] at this
          exact this
        simp only [h₁, P, ← Finset.mul_sum]; ring
      simp only [e] at h
      rw [integral_const_mul] at h
      exact nonneg_of_mul_nonneg_right h (by positivity)
    have P0 : ∫ z, P z ∂μ = 0 := by
      have h₁ := test one₁
      have h₂ := test one₂
      simp only [one_mul, neg_mul, integral_neg] at h₁ h₂
      linarith
    have H0 : ∫ z, H z ∂μ = 0 := by
      have d := mean_deriv μ b (g := fun _ => 1) continuous_const τ l₂ nσ s0
      have := d.unique (hasDerivAt_const _ _)
      simp only [one_mul] at this
      exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero (pow_ne_zero _ s0.ne'))
    have Pf := test weak
    let χ : E → ℝ := (closedBall (0 : E) (1/2)).indicator fun _ => 1
    have vol : ∫ z, χ (s⁻¹ • τ z) ∂μ = J*(s^Fintype.card κ*V) := by
      rw [integral_linear μ τ dτ fun y => χ (s⁻¹ • y), Measure.integral_comp_inv_smul_of_nonneg μ _ s0.le, fr,
        smul_eq_mul, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one]
    have mχ : Measurable fun z => χ (s⁻¹ • τ z) :=
      (measurable_const.indicator measurableSet_closedBall).comp (τ.continuous.const_smul _).measurable
    have iχ : Integrable (fun z => χ (s⁻¹ • τ z)) μ := by
      refine ((integrable_indicator_iff (measurableSet_closedBall (x := (0 : E)) (ε := s))).mpr
        (integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne)).mono' mχ.aestronglyMeasurable
          (.of_forall fun z => ?_)
      by_cases hz : z ∈ closedBall (0 : E) s
      · rw [indicator_of_mem hz]
        simp only [χ, indicator]
        split_ifs <;> simp
      · rw [indicator_of_notMem hz]
        rw [mem_closedBall_zero_iff, not_le] at hz
        have h : 1/2 < ‖s⁻¹ • τ z‖ := by
          have h : ‖z‖ ≤ 2*‖τ z‖ := by
            calc ‖z‖ = ‖σ x (τ z)‖ := by rw [l₂]
              _ ≤ ‖σ x‖*‖τ z‖ := (σ x).le_opNorm _
              _ ≤ _ := mul_le_mul_of_nonneg_right nσ (norm_nonneg _)
          rw [norm_smul, norm_inv, Real.norm_of_nonneg s0.le, inv_mul_eq_div, lt_div_iff₀ s0]
          linarith
        have : s⁻¹ • τ z ∉ closedBall (0 : E) (1/2) := by rwa [mem_closedBall_zero_iff, not_le]
        simp only [χ, indicator_of_notMem this, norm_zero, le_refl]
    have pt (z : E) : -((B*s)*(N*(C₁*(δ*s)))*χ (s⁻¹ • τ z)) ≤
        (f (x+z)*H z-f x*H z)-((w x)⁻¹*(f (x+z)*P z)-(w x)⁻¹*f x*P z) := by
      by_cases hz : ‖s⁻¹ • τ z‖ ≤ 1/2
      swap
      · have h₁ : H z = 0 := by simp only [H, hb_zero (not_le.mp hz).le, Finset.sum_const_zero]
        have h₂ : P z = 0 := by simp only [P, hb_zero (not_le.mp hz).le, Finset.sum_const_zero, zero_mul]
        have : s⁻¹ • τ z ∉ closedBall (0 : E) (1/2) := by rwa [mem_closedBall_zero_iff]
        simp only [h₁, h₂, χ, indicator_of_notMem this]
        simp
      have mem : s⁻¹ • τ z ∈ closedBall (0 : E) (1/2) := by rwa [mem_closedBall_zero_iff]
      have zs : ‖z‖ ≤ s := by
        have h : ‖z‖ ≤ 2*‖τ z‖ := by
          calc ‖z‖ = ‖σ x (τ z)‖ := by rw [l₂]
            _ ≤ ‖σ x‖*‖τ z‖ := (σ x).le_opNorm _
            _ ≤ _ := mul_le_mul_of_nonneg_right nσ (norm_nonneg _)
        rw [norm_smul, norm_inv, Real.norm_of_nonneg s0.le, inv_mul_eq_div, div_le_iff₀ s0] at hz
        linarith
      have zx : x+z-x = z := add_sub_cancel_left _ _
      have zt : ‖x+z-x‖ ≤ t := by rw [zx]; exact zs.trans st
      have dz : δ*‖z‖ ≤ δ*s := mul_le_mul_of_nonneg_left zs δ0
      have near (k : κ) : |hb (s⁻¹ • τ z) (v k z)*(w (x+z)/w x)-hb (s⁻¹ • τ z) (b k)| ≤ C₁*(δ*s) := by
        refine hC₁ E _ _ _ _ _ (b.orthonormal.1 k) sm ?_ ?_
        · have h := (τ.comp (σ (x+z))-1).le_of_opNorm_le (hσ _ zt) (b k)
          rw [b.orthonormal.1 k, mul_one, zx] at h
          exact le_trans h dz
        · have := hw _ zt
          rw [zx] at this
          exact this.trans dz
      have e : (f (x+z)*H z-f x*H z)-((w x)⁻¹*(f (x+z)*P z)-(w x)⁻¹*f x*P z) =
          -((f (x+z)-f x)*∑ k, (hb (s⁻¹ • τ z) (v k z)*(w (x+z)/w x)-hb (s⁻¹ • τ z) (b k))) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        simp only [H, P]; ring
      have a₁ : |∑ k, (hb (s⁻¹ • τ z) (v k z)*(w (x+z)/w x)-hb (s⁻¹ • τ z) (b k))| ≤ N*(C₁*(δ*s)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => near k).trans ?_)
        rw [Finset.card_univ, nsmul_eq_mul]
      have a₂ : |f (x+z)-f x| ≤ B*s := by
        have := hf _ zt
        rw [zx] at this
        exact this.trans (mul_le_mul_of_nonneg_left zs B0)
      rw [e, show χ (s⁻¹ • τ z) = 1 from indicator_of_mem mem _, mul_one]
      refine neg_le_neg ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul a₂ a₁ (abs_nonneg _) (by positivity)
    have cf' : Continuous fun z => f (x+z) := by fun_prop
    have i₁ := iH cf'
    have i₂ : Integrable (fun z => f x*H z) μ := iH continuous_const
    have i₃ := (iP cf').const_mul (w x)⁻¹
    have i₄ : Integrable (fun z => (w x)⁻¹*f x*P z) μ := iP continuous_const
    have int := integral_mono (iχ.const_mul ((B*s)*(N*(C₁*(δ*s))))).neg ((i₁.sub i₂).sub (i₃.sub i₄)) pt
    have l₀ : ∫ z, (-fun z => (B*s)*(N*(C₁*(δ*s)))*χ (s⁻¹ • τ z)) z ∂μ =
        -(N*C₁*V*J*(s^Fintype.card κ)*(B*s)*(δ*s)) := by
      simp only [Pi.neg_apply]
      rw [integral_neg, integral_const_mul, vol]; ring
    have r₀ : ∫ z, (((fun z => f (x+z)*H z)-fun z => f x*H z)-((fun z => (w x)⁻¹*(f (x+z)*P z))-
        fun z => (w x)⁻¹*f x*P z)) z ∂μ = ∫ z, f (x+z)*H z ∂μ-(w x)⁻¹*∫ z, f (x+z)*P z ∂μ := by
      rw [integral_sub' (i₁.sub i₂) (i₃.sub i₄), integral_sub' i₁ i₂, integral_sub' i₃ i₄, integral_const_mul,
        integral_const_mul, integral_const_mul, H0, P0]
      ring
    have int' := (l₀.symm.le.trans int).trans r₀.le
    have : 0 ≤ (w x)⁻¹*∫ z, f (x+z)*P z ∂μ := mul_nonneg (inv_nonneg.mpr wx.le) Pf
    change _ ≤ ∫ z, f (x+z)*H z ∂μ
    linarith
  let G (s : ℝ) : ℝ := ∫ y, f (x+s • y)*bump (τ y) ∂μ
  have dG {s : ℝ} (s0 : 0 < s) := mean_deriv μ b (g := fun z => f (x+z)) (by fun_prop) τ l₂ nσ s0
  let Q := N*C₁*V*J*B*δ
  have Q0 : 0 ≤ Q := by positivity
  have cG : Continuous G := by
    refine continuous_parametric_integral_of_continuous (f := fun s y => f (x+s • y)*bump (τ y)) (μ := μ)
      (s := closedBall 0 1) ?_ (isCompact_closedBall 0 1) |>.congr fun s => ?_
    · have := (bump_smooth (E := E)).continuous
      exact (cf.comp (by fun_prop)).mul (this.comp (by fun_prop))
    · refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      rw [mem_closedBall_zero_iff, not_le] at hy
      have h : ‖y‖ ≤ 2*‖τ y‖ := by
        calc ‖y‖ = ‖σ x (τ y)‖ := by rw [l₂]
          _ ≤ ‖σ x‖*‖τ y‖ := (σ x).le_opNorm _
          _ ≤ _ := mul_le_mul_of_nonneg_right nσ (norm_nonneg _)
      rw [bump_zero (by linarith), mul_zero]
  have mono : MonotoneOn (fun s => G s+Q*s^2) (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (by fun_prop) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact ((dG hs.1).add ((hasDerivAt_pow 2 s).const_mul Q)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have s0 := hs.1
      have d : HasDerivAt (fun s => G s+Q*s^2) _ s := (dG hs.1).add ((hasDerivAt_pow 2 s).const_mul Q)
      rw [d.deriv]
      have h := mul_le_mul_of_nonneg_left (lap hs.1 hs.2.le) (by positivity : 0 ≤ (s^(Fintype.card κ+1))⁻¹)
      have e : (s^(Fintype.card κ+1))⁻¹*-(N*C₁*V*J*(s^Fintype.card κ)*(B*s)*(δ*s)) = -(Q*s) := by
        have := s0.ne'
        simp only [Q]; rw [pow_succ]; field_simp
      rw [e] at h
      have : 0 ≤ Q*s := by positivity
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      linarith
  have h := mono ⟨le_rfl, t0.le⟩ ⟨t0.le, le_rfl⟩ t0.le
  have G0 : G 0 = f x*∫ y, bump (τ y) ∂μ := by
    simp only [G, zero_smul, add_zero, integral_const_mul]
  simp only [G0] at h
  have m1 : m ≠ 0 := mp.ne'
  have e : N*C₁*V/m*B*δ*t^2*∫ y, bump (τ y) ∂μ = Q*t^2 := by
    rw [mass]; simp only [Q]; field_simp
  rw [e]
  simpa using h
end Mean
end HarmonicMaps
