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

public import LeanK6.SphereIntegrality.HarmonicMaps.Tend
public import LeanK6.SphereIntegrality.HarmonicMaps.Contact
public import LeanK6.SphereIntegrality.HarmonicMaps.Push
public import LeanK6.SphereIntegrality.HarmonicMaps.Fine

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The limit is a harmonic map -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open HMap (retr retr_in retr_norm retr_lip)
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.Net
open scoped ContDiff RealInnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

/-- The weak inequality only depends on the coefficients in the open set. -/
theorem WeakSub.swap {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {ι : Type} [Fintype ι] {b : OrthonormalBasis ι ℝ E} {σ σ' : E → E →L[ℝ] E} {w w' f f' : E → ℝ} {U : Set E}
    (h : WeakSub μ b σ w U f) (e₁ : ∀ x ∈ U, σ x = σ' x) (e₂ : ∀ x ∈ U, w x = w' x) (e₃ : ∀ x ∈ U, f x = f' x) : WeakSub μ b σ' w' U f' := by
  intro ψ sψ cψ sup pos
  refine (h ψ sψ cψ sup pos).trans_eq (integral_congr_ae (.of_forall fun z => ?_))
  beta_reduce
  by_cases hz : z ∈ tsupport ψ
  · rw [e₁ z (sup hz), e₂ z (sup hz), e₃ z (sup hz)]
  · rw [hess_zero hz]; simp

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {A : ClosedHermitianForm Γ X} {s : A.Scale} [MeasurableSpace A.E] [BorelSpace A.E]
  {Y : Type} [MetricSpace Y] [Hadamard Y] [ProperSpace Y] [MulAction Γ Y] [IsIsometricSMul Γ Y] {u₀ : X → Y} {U : ℝ → X → Y} {F : Filter ℝ} {u : X → Y}

theorem test_bound {Z : Type*} [MetricSpace Z] [Hadamard Z] {G : Z → ℝ} (hG : Test G) : ∃ B, 0 ≤ B ∧ ∀ x y, |G x-G y| ≤ B*dist x y := by
  obtain ⟨-, B, hB⟩ := hG
  exact ⟨|B|, abs_nonneg _, fun x y => (hB x y).trans (by gcongr; exact le_abs_self B)⟩

theorem Test.cont {Z : Type*} [MetricSpace Z] [Hadamard Z] {G : Z → ℝ} (hG : Test G) : Continuous G := by
  obtain ⟨B, B0, hB⟩ := test_bound hG
  exact (LipschitzWith.of_dist_le_mul (K := ⟨B, B0⟩) fun x y => by rw [Real.dist_eq]; exact hB x y).continuous

theorem retr_cont {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {r : ℝ} (r0 : 0 < r) : Continuous (retr (E := E) r) :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun x y : E => by rw [dist_eq_norm, dist_eq_norm]; exact retr_lip r0 x y).continuous

/-- The local data at a point. -/
structure Spot (L : Lim s u₀ U F u) (p : X) where
  w : Walk s p
  K : ℝ
  ρ : ℝ
  K0 : 0 ≤ K
  ρ0 : 0 < ρ
  hρ : 2*ρ ≤ w.r/2
  lip : ∀ y ∈ closedBall (0 : A.E) (2*ρ), ∀ y' ∈ closedBall (0 : A.E) (2*ρ), dist (u (A.c p y)) (u (A.c p y')) ≤ K*‖y-y'‖
  lim : ∀ η, 0 < η → ∀ᶠ h in F, ∀ y ∈ closedBall (0 : A.E) (2*ρ), dist (U h (A.c p y)) (u (A.c p y)) ≤ η

theorem Lim.spot (L : Lim s u₀ U F u) (p : X) : Nonempty (Spot L p) := by
  obtain ⟨w⟩ := exists_walk s p
  obtain ⟨K, ρ, K0, ρ0, -, h₁, -, h₃⟩ := L.loc p
  have r0 := w.r0
  have le : 2*min (ρ/2) (w.r/4) ≤ ρ := by linarith [min_le_left (ρ/2) (w.r/4)]
  exact ⟨⟨w, K, min (ρ/2) (w.r/4), K0, lt_min (by positivity) (by positivity), by linarith [min_le_right (ρ/2) (w.r/4)],
    fun y hy y' hy' => h₁ y (closedBall_subset_closedBall le hy) y' (closedBall_subset_closedBall le hy'),
    fun η η0 => (h₃ η η0).mono fun h hh y hy => hh y (closedBall_subset_closedBall le hy)⟩⟩

namespace Spot
variable {L : Lim s u₀ U F u} {p : X} (S : Spot L p)

theorem r_le {y : A.E} (hy : y ∈ closedBall (0 : A.E) (2*S.ρ)) : y ∈ closedBall (0 : A.E) (S.w.r/2) := closedBall_subset_closedBall S.hρ hy

theorem small : ∀ᶠ h in F, 0 < h ∧ h < S.w.h₀/2 ∧ 2*(h*S.w.R) ≤ S.ρ := by
  have R0 : 0 < S.w.R := by linarith [S.w.hR]
  have ρ0 := S.ρ0
  have h0 := S.w.h0
  filter_upwards [L.le (Ioo_mem_nhdsGT (lt_min (by positivity : 0 < S.w.h₀/2) (by positivity : 0 < S.ρ/(2*S.w.R))))] with h hh
  have a := lt_min_iff.mp hh.2
  have := (lt_div_iff₀ (by positivity)).mp a.2
  exact ⟨hh.1, a.1, by linarith⟩

theorem stay {h : ℝ} (h0 : 0 < h) (hh : 2*(h*S.w.R) ≤ S.ρ) {y : A.E} (hy : y ∈ closedBall (0 : A.E) S.ρ) {ζ : A.E} (hζ : ‖ζ‖ ≤ S.w.R) :
    y+h • S.w.τ y ζ ∈ closedBall (0 : A.E) (2*S.ρ) := by
  have hy' : y ∈ ball (0 : A.E) S.w.r := closedBall_subset_ball (by linarith [S.hρ, S.w.r0, S.ρ0]) hy
  have n := (S.w.τ y).le_of_opNorm_le (near_one (S.w.near y hy')).1 ζ
  rw [mem_closedBall_zero_iff] at hy ⊢
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg h0.le]
  have : h*‖S.w.τ y ζ‖ ≤ h*(2*S.w.R) := by gcongr; exact n.trans (by gcongr)
  linarith

/-- The maps stay at a bounded distance from the initial map. -/
theorem bounded (hu : Cts s.net u₀) : ∃ C, 0 ≤ C ∧ ∀ᶠ h in F, ∀ y ∈ closedBall (0 : A.E) S.ρ, ∀ ζ, ‖ζ‖ ≤ S.w.R → dist (u₀ (A.c p y)) (S.w.see (U h) h y ζ) ≤ C := by
  let _ := A.top
  have ρ0 := S.ρ0
  have sub : closedBall (0 : A.E) S.ρ ⊆ ball 0 (A.r p) := fun y hy => S.w.in_ball (by
    rw [mem_closedBall_zero_iff] at hy; linarith [S.hρ, S.w.r0])
  have c : ContinuousOn (fun y => dist (u₀ (A.c p y)) (u p)) (closedBall (0 : A.E) S.ρ) :=
    continuous_dist.comp_continuousOn ((((cts_iff.mp hu).comp_continuousOn (A.cont p)).mono sub).prodMk continuousOn_const)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : A.E) S.ρ).exists_bound_of_continuousOn c
  have K0 := S.K0
  refine ⟨|C|+(S.K*(2*S.ρ)+1), by positivity, ?_⟩
  filter_upwards [S.small, S.lim 1 one_pos] with h h₁ h₂ y hy ζ hζ
  have m := S.stay h₁.1 h₁.2.2 hy hζ
  have hy2 : y ∈ closedBall (0 : A.E) (2*S.ρ) := closedBall_subset_closedBall (by linarith) hy
  rw [S.w.see_eq h₁.1 h₁.2.1.le (S.r_le hy2) hζ]
  have a₁ := h₂ _ m
  have a₂ := S.lip _ m 0 (mem_closedBall_self (by positivity))
  rw [A.centre, sub_zero] at a₂
  have a₃ : dist (u₀ (A.c p y)) (u p) ≤ |C| := ((le_abs_self _).trans (hC y hy)).trans (le_abs_self C)
  have a₄ := dist_triangle4 (u₀ (A.c p y)) (u p) (u (A.c p (y+h • S.w.τ y ζ))) (U h (A.c p (y+h • S.w.τ y ζ)))
  rw [dist_comm (u p), dist_comm (u (A.c p (y+h • S.w.τ y ζ))) (U h _)] at a₄
  have a₅ : S.K*‖y+h • S.w.τ y ζ‖ ≤ S.K*(2*S.ρ) := by gcongr; exact mem_closedBall_zero_iff.mp m
  linarith

/-- The local map, extended to the whole space. -/
def loc (S : Spot L p) (V : X → Y) (y : A.E) : Y := V (A.c p (retr S.w.r y))

theorem loc_cont {V : X → Y} (hV : Cts s.net V) : Continuous (S.loc V) := by
  let _ := A.top
  exact ((cts_iff.mp hV).comp_continuousOn (A.cont p)).comp_continuous (retr_cont S.w.r0) fun y => S.w.in_ball (retr_norm S.w.r0 y)

theorem loc_eq (V : X → Y) {y : A.E} (hy : y ∈ closedBall (0 : A.E) (2*S.ρ)) : S.loc V y = V (A.c p y) := by
  rw [loc, retr_in S.w.r0 (by rw [mem_closedBall_zero_iff] at hy; linarith [S.hρ, S.w.r0])]

/-- The coefficients of the operator, extended to the whole space. -/
def σ (S : Spot L p) (y : A.E) : A.E →L[ℝ] A.E := S.w.τ (retr S.ρ y)
def om (S : Spot L p) (y : A.E) : ℝ := S.w.wt (retr S.ρ y)
def v (S : Spot L p) (y : A.E) : Y := u (A.c p (retr S.ρ y))

theorem retr_ball {y : A.E} (hy : y ∈ ball (0 : A.E) S.ρ) : retr S.ρ y = y := retr_in S.ρ0 (mem_ball_zero_iff.mp hy).le

theorem retr_mem (y : A.E) : retr S.ρ y ∈ ball (0 : A.E) S.w.r := by
  rw [mem_ball_zero_iff]
  linarith [retr_norm S.ρ0 y, S.hρ, S.w.r0, S.ρ0]

theorem v_lip (y y' : A.E) : dist (S.v y) (S.v y') ≤ 2*S.K*‖y-y'‖ := by
  have m (y : A.E) : retr S.ρ y ∈ closedBall (0 : A.E) (2*S.ρ) := mem_closedBall_zero_iff.mpr (by linarith [retr_norm S.ρ0 y, S.ρ0])
  have K0 := S.K0
  calc _ ≤ S.K*‖retr S.ρ y-retr S.ρ y'‖ := S.lip _ (m y) _ (m y')
    _ ≤ S.K*(2*‖y-y'‖) := by gcongr; exact retr_lip S.ρ0 y y'
    _ = _ := by ring

theorem v_cont : Continuous S.v :=
  (LipschitzWith.of_dist_le_mul (K := ⟨2*S.K, by have := S.K0; positivity⟩) fun x y => by rw [dist_eq_norm x]; exact S.v_lip x y).continuous

theorem lim_loc {η : ℝ} (η0 : 0 < η) : ∀ᶠ h in F, ∀ y ∈ closedBall (0 : A.E) S.ρ, dist (S.loc (U h) y) (S.v y) ≤ η := by
  filter_upwards [S.lim η η0] with h hh y hy
  have hy2 : y ∈ closedBall (0 : A.E) (2*S.ρ) := closedBall_subset_closedBall (by linarith [S.ρ0]) hy
  rw [S.loc_eq _ hy2, v, retr_in S.ρ0 (mem_closedBall_zero_iff.mp hy)]
  exact hh y hy2

theorem mass_ev (L : Lim s u₀ U F u) : ∀ᶠ h in F, ∀ x, 0 < mass s h x := L.sol.mono fun h hh => hh.next.1

/-- The operator has no term of order zero. -/
theorem geo {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ A.E) : Geo volume b S.σ S.om S.ρ := by
  have r0 := S.w.r0
  have ρ0 := S.ρ0
  have b2 {x : A.E} (hx : x ∈ ball (0 : A.E) S.ρ) : x ∈ closedBall (0 : A.E) (S.w.r/2) :=
    S.r_le (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx))
  refine ⟨ρ0, S.w.sτ.continuousOn.comp_continuous (retr_cont ρ0) S.retr_mem, S.w.wt_smooth.continuousOn.comp_continuous (retr_cont ρ0) S.retr_mem, ?_, ?_, ?_, fun a => ?_⟩
  · rw [σ, S.retr_ball (mem_ball_self ρ0), S.w.τ0]
  · rw [om, S.retr_ball (mem_ball_self ρ0), Walk.wt, cometric_zero, dens_one]
  · obtain ⟨C, C0, hC⟩ := S.w.τ_lip
    obtain ⟨D, hD⟩ := (S.w.wt_smooth.mono (closedBall_subset_ball (by linarith : S.w.r/2 < S.w.r)) |>.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
      (by norm_num) (convex_closedBall _ _) (isCompact_closedBall _ _)
    refine ⟨C+D, by positivity, fun x hx x' hx' => ?_, fun x hx x' hx' => ?_⟩
    · rw [σ, σ, S.retr_ball hx, S.retr_ball hx']
      refine (hC x (b2 hx) x' (b2 hx')).trans ?_
      gcongr
      linarith [NNReal.coe_nonneg D]
    · rw [om, om, S.retr_ball hx, S.retr_ball hx']
      have := hD.dist_le_mul x (b2 hx) x' (b2 hx')
      rw [Real.dist_eq, dist_eq_norm] at this
      refine this.trans ?_
      gcongr
      linarith
  · refine (S.w.weak b (ρ := S.ρ) (by linarith [S.hρ]) L.ne L.le (φ := fun _ _ => a) (f := fun _ => a) (.of_forall fun _ => continuous_const) continuous_const
      (fun η η0 => .of_forall fun h y _ => by rw [sub_self, abs_zero]; exact η0.le) le_rfl (.of_forall fun h y _ => ?_)).swap
      (fun x hx => by rw [σ, S.retr_ball hx]) (fun x hx => by rw [om, S.retr_ball hx]) fun _ _ => rfl
    rw [integral_mul_const, zero_mul, add_zero, Walk.tot]

theorem frame {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ A.E) {x : A.E} (hx : x ∈ ball (0 : A.E) S.ρ) : Frame (re (A.a p x)) fun k => S.σ x (b k) := by
  intro v
  have hx' : x ∈ ball (0 : A.E) S.w.r := by have := S.retr_mem x; rwa [S.retr_ball hx] at this
  simp only [σ, S.retr_ball hx]
  have adj (a c : A.E) : ⟪S.w.τ x a, c⟫ = ⟪a, S.w.τ x c⟫ := by
    conv_lhs => rw [← S.w.sa x hx']
    rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [adj, ← map_smul]
  rw [← map_sum, b.sum_repr']
  exact congrArg (fun T : A.E →L[ℝ] A.E => T v) (S.w.sq x hx')
end Spot
end HarmonicMaps
