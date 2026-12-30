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
public import LeanK6.SphereIntegrality.HarmonicMaps.Couple
public import LeanK6.SphereIntegrality.HarmonicMaps.Convex

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Harmonic maps to Hadamard spaces

The two inequalities of a harmonic map which are used: a convex function of
the map is a subsolution in the weak sense, and a convex function of a pair of
values is a subsolution in the viscosity sense for every coupling. Both pass to
maps which preserve midpoints (`HMap.map`). -/
noncomputable section
namespace HarmonicMaps
open MeasureTheory Filter Topology Metric Set Module Hadamard
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped RealInnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {κ : Type} [Fintype κ] (b : OrthonormalBasis κ ℝ E)

theorem hess_zero {ψ : E → ℝ} {z : E} (hz : z ∉ tsupport ψ) : hess ψ z = 0 := by
  have h₁ : ψ =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hz
  have h₂ : fderiv ℝ ψ =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [h₁.eventually_nhds] with w hw
    rw [Filter.EventuallyEq.fderiv_eq hw]; simp
  rw [hess, h₂.fderiv_eq]; simp

theorem WeakSub.congr {σ : E → E →L[ℝ] E} {w : E → ℝ} {U : Set E} {f g : E → ℝ} (h : WeakSub μ b σ w U f)
    (e : ∀ x ∈ U, f x = g x) : WeakSub μ b σ w U g := fun ψ s c t p => by
  refine (h ψ s c t p).trans_eq (integral_congr_ae (.of_forall fun z => ?_))
  by_cases hz : z ∈ tsupport ψ
  · simp only [e z (t hz)]
  · simp only [hess_zero hz, _root_.zero_apply, Finset.sum_const_zero, zero_mul, mul_zero]

theorem WeakSub.mono {σ : E → E →L[ℝ] E} {w : E → ℝ} {U V : Set E} {f : E → ℝ} (h : WeakSub μ b σ w V f)
    (UV : U ⊆ V) : WeakSub μ b σ w U f := fun ψ s c t p => h ψ s c (t.trans UV) p

/-- A convex Lipschitz function. -/
def Test {Y : Type*} [MetricSpace Y] [Hadamard Y] (F : Y → ℝ) : Prop :=
  ConvFun F ∧ ∃ B : ℝ, ∀ x y, |F x-F y| ≤ B*dist x y

/-- A harmonic map on the ball of radius `R` for the operator with the square root `σ` and the weight `w`. -/
structure HMap {Y : Type*} [MetricSpace Y] [Hadamard Y] (σ : E → E →L[ℝ] E) (w : E → ℝ) (R : ℝ) (u : E → Y) : Prop where
  lip : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ x x', dist (u x) (u x') ≤ Λ*‖x-x'‖
  sub : ∀ F : Y → ℝ, Test F → WeakSub μ b σ w (ball 0 R) fun x => F (u x)
  vis : ∀ F : WithLp 2 (Y × Y) → ℝ, Test F → ∀ P : E ≃ₗᵢ[ℝ] E, ∀ x ∈ ball (0 : E) R, ∀ x' ∈ ball (0 : E) R,
    Vis (fun k => pr (σ x (b k)) (σ x' (P (b k)))) (fun z => F (WithLp.toLp 2 (u (one E z), u (two E z)))) (pr x x')

namespace HMap
variable {Y Z : Type*} [MetricSpace Y] [Hadamard Y] [MetricSpace Z] [Hadamard Z] {σ : E → E →L[ℝ] E} {w : E → ℝ}
  {R : ℝ} {u : E → Y}

theorem cont (h : HMap μ b σ w R u) : Continuous u := by
  obtain ⟨Λ, Λ0, hΛ⟩ := h.lip
  exact (LipschitzWith.of_dist_le_mul (K := ⟨Λ, Λ0⟩) fun x y => by rw [dist_eq_norm]; exact hΛ x y).continuous

theorem mono (h : HMap μ b σ w R u) {r : ℝ} (rR : r ≤ R) : HMap μ b σ w r u :=
  ⟨h.lip, fun F hF => (h.sub F hF).mono μ b (ball_subset_ball rR),
    fun F hF P x hx x' hx' => h.vis F hF P x (ball_subset_ball rR hx) x' (ball_subset_ball rR hx')⟩

/-- Harmonic maps only depend on their values in the ball. -/
theorem congr (h : HMap μ b σ w R u) {v : E → Y} (lip : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ x x', dist (v x) (v x') ≤ Λ*‖x-x'‖)
    (e : ∀ x ∈ ball (0 : E) R, u x = v x) : HMap μ b σ w R v := by
  refine ⟨lip, fun F hF => (h.sub F hF).congr μ b fun x hx => by rw [e x hx], fun F hF P x hx x' hx' p B ab => ?_⟩
  refine h.vis F hF P x hx x' hx' p B (ab.of_le ?_ ?_)
  · have o₁ : ∀ᶠ z in 𝓝 (0 : WithLp 2 (E × E)), one E (pr x x'+z) ∈ ball (0 : E) R :=
      ((one E).continuous.comp (continuous_const.add continuous_id)).continuousAt.eventually
        (isOpen_ball.mem_nhds (by simpa using hx))
    have o₂ : ∀ᶠ z in 𝓝 (0 : WithLp 2 (E × E)), two E (pr x x'+z) ∈ ball (0 : E) R :=
      ((two E).continuous.comp (continuous_const.add continuous_id)).continuousAt.eventually
        (isOpen_ball.mem_nhds (by simpa using hx'))
    filter_upwards [o₁, o₂] with z h₁ h₂
    rw [e _ h₁, e _ h₂]
  · simp only [one_pr, two_pr, e x hx, e x' hx']

/-- The image under a map which preserves midpoints. -/
theorem map (h : HMap μ b σ w R u) {C : Set Y} (hC : Conv C) (hu : ∀ x, u x ∈ C) {Φ : Y → Z} {A : ℝ} (A0 : 0 ≤ A)
    (lip : ∀ x ∈ C, ∀ y ∈ C, dist (Φ x) (Φ y) ≤ A*dist x y) (hm : ∀ x ∈ C, ∀ y ∈ C, Φ (mid x y) = mid (Φ x) (Φ y)) :
    HMap μ b σ w R fun x => Φ (u x) := by
  have ne : C.Nonempty := ⟨_, hu 0⟩
  refine ⟨?_, fun F hF => ?_, fun F hF P x hx x' hx' => ?_⟩
  · obtain ⟨Λ, Λ0, hΛ⟩ := h.lip
    refine ⟨A*Λ, by positivity, fun x x' => (lip _ (hu x) _ (hu x')).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hΛ x x') A0
  · obtain ⟨conv, B, hB⟩ := hF
    obtain ⟨G, hG, lG, eG⟩ := extend_conv hC ne (F := fun y => F (Φ y)) (L := |B| * A) (by positivity)
      (fun x hx y hy => (hB _ _).trans (by
        rw [mul_assoc]
        exact mul_le_mul (le_abs_self B) (lip x hx y hy) dist_nonneg (abs_nonneg B)))
      fun x hx y hy => by rw [hm x hx y hy]; exact conv _ _
    have := h.sub G ⟨hG, _, lG⟩
    simpa only [eG _ (hu _)] using this
  · obtain ⟨conv, B, hB⟩ := hF
    let C₂ : Set (WithLp 2 (Y × Y)) := {q | q.fst ∈ C ∧ q.snd ∈ C}
    have c₂ : Conv C₂ := fun p hp q hq => ⟨hC _ hp.1 _ hq.1, hC _ hp.2 _ hq.2⟩
    let Φ₂ (q : WithLp 2 (Y × Y)) : WithLp 2 (Z × Z) := WithLp.toLp 2 (Φ q.fst, Φ q.snd)
    have l₂ : ∀ p ∈ C₂, ∀ q ∈ C₂, dist (Φ₂ p) (Φ₂ q) ≤ A*dist p q := fun p hp q hq => by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [prod_sq, mul_pow, prod_sq, mul_add, ← mul_pow, ← mul_pow]
      exact add_le_add (pow_le_pow_left₀ dist_nonneg (lip _ hp.1 _ hq.1) 2) (pow_le_pow_left₀ dist_nonneg (lip _ hp.2 _ hq.2) 2)
    obtain ⟨G, hG, lG, eG⟩ := extend_conv c₂ ⟨WithLp.toLp 2 (u 0, u 0), hu 0, hu 0⟩ (F := fun y => F (Φ₂ y))
      (L := |B| * A) (by positivity) (fun x hx y hy => (hB _ _).trans (by
        rw [mul_assoc]
        exact mul_le_mul (le_abs_self B) (l₂ x hx y hy) dist_nonneg (abs_nonneg B)))
      fun p hp q hq => by
        have : Φ₂ (mid p q) = mid (Φ₂ p) (Φ₂ q) := by
          change WithLp.toLp 2 (Φ (mid p.fst q.fst), Φ (mid p.snd q.snd)) = WithLp.toLp 2 (_, _)
          rw [hm _ hp.1 _ hq.1, hm _ hp.2 _ hq.2]; rfl
        simp only [this]; exact conv _ _
    have := h.vis G ⟨hG, _, lG⟩ P x hx x' hx'
    have e : (fun z => G (WithLp.toLp 2 (u (one E z), u (two E z)))) =
        fun z => F (WithLp.toLp 2 (Φ (u (one E z)), Φ (u (two E z)))) := funext fun z => eG _ ⟨hu _, hu _⟩
    rwa [e] at this

/-- The radial retraction to a ball. -/
def retr (s : ℝ) (x : E) : E := (s/max s ‖x‖) • x

theorem retr_in {s : ℝ} (s0 : 0 < s) {x : E} (hx : ‖x‖ ≤ s) : retr s x = x := by
  rw [retr, max_eq_left hx, div_self s0.ne', one_smul]

theorem retr_norm {s : ℝ} (s0 : 0 < s) (x : E) : ‖retr s x‖ ≤ s := by
  have m0 : 0 < max s ‖x‖ := lt_max_of_lt_left s0
  rw [retr, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ m0]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) s0.le

theorem retr_lip {s : ℝ} (s0 : 0 < s) (x y : E) : ‖retr s x-retr s y‖ ≤ 2*‖x-y‖ := by
  have m0 : 0 < max s ‖x‖ := lt_max_of_lt_left s0
  have m1 : 0 < max s ‖y‖ := lt_max_of_lt_left s0
  have e : retr s x-retr s y = (s/max s ‖x‖) • (x-y)+(s/max s ‖x‖-s/max s ‖y‖) • y := by
    simp only [retr]; module
  have a₁ : s/max s ‖x‖ ≤ 1 := (div_le_one m0).mpr (le_max_left _ _)
  have a₂ : |max s ‖y‖-max s ‖x‖| ≤ ‖x-y‖ := by
    rw [max_comm s, max_comm s, norm_sub_rev]
    exact (abs_max_sub_max_le_abs ‖y‖ ‖x‖ s).trans (abs_norm_sub_norm_le y x)
  have a₃ : |s/max s ‖x‖-s/max s ‖y‖| * ‖y‖ ≤ ‖x-y‖ := by
    have : s/max s ‖x‖-s/max s ‖y‖ = s/max s ‖x‖*((max s ‖y‖-max s ‖x‖)/max s ‖y‖) := by field_simp
    rw [this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ s/max s ‖x‖), abs_div, abs_of_pos m1, mul_assoc,
      div_mul_eq_mul_div |_|]
    have b₁ : |max s ‖y‖-max s ‖x‖| * ‖y‖/max s ‖y‖ ≤ ‖x-y‖ := by
      rw [div_le_iff₀ m1]
      exact mul_le_mul a₂ (le_max_right _ _) (norm_nonneg _) (norm_nonneg _)
    exact (mul_le_mul a₁ b₁ (by positivity) zero_le_one).trans_eq (one_mul _)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  have := mul_le_mul_of_nonneg_right a₁ (norm_nonneg (x-y))
  linarith

end HMap
end HarmonicMaps
