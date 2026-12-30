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

public import LeanK6.SphereIntegrality.HarmonicMaps.Lead

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The uniform expansion of a test function along a step -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.Net
open scoped ContDiff RealInnerProductSpace

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem hess_lip {ψ : E → ℝ} (sψ : ContDiff ℝ ∞ ψ) (cψ : HasCompactSupport ψ) : ∃ C, LipschitzWith C (fderiv ℝ (fderiv ℝ ψ)) := by
  have s₁ : ContDiff ℝ ∞ (fderiv ℝ ψ) := sψ.fderiv_right (by simp)
  have s₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ ψ)) := s₁.fderiv_right (by simp)
  have c₂ : HasCompactSupport (fderiv ℝ (fderiv ℝ ψ)) := (cψ.fderiv ℝ).fderiv ℝ
  exact s₂.lipschitzWith_of_hasCompactSupport c₂ (by simp)

theorem grad_bound {ψ : E → ℝ} (sψ : ContDiff ℝ ∞ ψ) (cψ : HasCompactSupport ψ) : ∃ D, 0 ≤ D ∧ ∀ y, ‖fderiv ℝ ψ y‖ ≤ D := by
  have s₁ : ContDiff ℝ ∞ (fderiv ℝ ψ) := sψ.fderiv_right (by simp)
  have c₁ : HasCompactSupport (fderiv ℝ ψ) := cψ.fderiv ℝ
  obtain ⟨D, hD⟩ := c₁.exists_bound_of_continuous s₁.continuous
  exact ⟨D, (norm_nonneg _).trans (hD 0), hD⟩

theorem hess_bound {ψ : E → ℝ} (sψ : ContDiff ℝ ∞ ψ) (cψ : HasCompactSupport ψ) : ∃ D, 0 ≤ D ∧ ∀ y v, |fderiv ℝ (fderiv ℝ ψ) y v v| ≤ D*‖v‖*‖v‖ := by
  have s₁ : ContDiff ℝ ∞ (fderiv ℝ ψ) := sψ.fderiv_right (by simp)
  obtain ⟨C, hC⟩ := s₁.lipschitzWith_of_hasCompactSupport (cψ.fderiv ℝ) (by simp)
  refine ⟨C, C.2, fun y v => ((fderiv ℝ (fderiv ℝ ψ) y).le_opNorm₂ v v).trans ?_⟩
  gcongr
  exact norm_fderiv_le_of_lipschitz ℝ hC

/-- The first two derivatives are bounded. -/
theorem jet_bound {ψ : E → ℝ} (sψ : ContDiff ℝ ∞ ψ) (cψ : HasCompactSupport ψ) : ∃ D, 0 ≤ D ∧ (∀ y v, |fderiv ℝ ψ y v| ≤ D*‖v‖) ∧
    ∀ y v, |hess ψ y v v| ≤ D*‖v‖*‖v‖ := by
  obtain ⟨D, D0, hD⟩ := grad_bound sψ cψ
  obtain ⟨H, H0, hH⟩ := hess_bound sψ cψ
  refine ⟨D+H, by positivity, fun y v => ?_, fun y v => (hH y v).trans ?_⟩
  · refine ((fderiv ℝ ψ y).le_of_opNorm_le (hD y) v).trans ?_
    gcongr
    linarith
  · gcongr
    linarith

/-- The second derivative is uniformly Lipschitz. -/
theorem hess_unif {ψ : E → ℝ} (sψ : ContDiff ℝ ∞ ψ) (cψ : HasCompactSupport ψ) {ε : ℝ} (ε0 : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ z y, dist z y < δ →
    ‖hess ψ z-hess ψ y‖ ≤ ε := by
  obtain ⟨C, hC⟩ := hess_lip sψ cψ
  refine ⟨ε/(C+1), by positivity, fun z y h => ?_⟩
  have a := hC.dist_le_mul z y
  rw [dist_eq_norm] at a
  change ‖fderiv ℝ (fderiv ℝ ψ) z-fderiv ℝ (fderiv ℝ ψ) y‖ ≤ ε
  rw [lt_div_iff₀ (by positivity)] at h
  nlinarith [dist_nonneg (x := z) (y := y)]

theorem grad_unif {ψ : E → ℝ} (sψ : ContDiff ℝ ∞ ψ) (cψ : HasCompactSupport ψ) {ε : ℝ} (ε0 : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ y w v, ‖w‖ ≤ δ →
    |fderiv ℝ ψ (y+w) v-fderiv ℝ ψ y v-hess ψ y w v| ≤ ε*‖w‖*‖v‖ := by
  have s₁ : ContDiff ℝ ∞ (fderiv ℝ ψ) := sψ.fderiv_right (by simp)
  obtain ⟨δ, δ0, hδ⟩ := hess_unif sψ cψ ε0
  refine ⟨δ/2, by positivity, fun y w v hw => ?_⟩
  have d₂ (z : E) : HasFDerivAt (fderiv ℝ ψ) (hess ψ z) z := (s₁.differentiable (by simp) z).hasFDerivAt
  have := (convex_ball y δ).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := fderiv ℝ ψ) (f' := hess ψ) (φ := hess ψ y) (C := ε) (x := y) (y := y+w)
    (fun z _ => (d₂ z).hasFDerivWithinAt) (fun z hz => hδ z y hz) (mem_ball_self δ0) (by
      rw [mem_ball_iff_norm, add_sub_cancel_left]; linarith)
  rw [add_sub_cancel_left] at this
  exact ContinuousLinearMap.le_of_opNorm_le _ this v

/-- The expansion of order two, along a line. -/
theorem taylor_line {ψ : E → ℝ} (sψ : ContDiff ℝ ∞ ψ) (y v : E) {l b B : ℝ} (h : ∀ t ∈ Ico (0 : ℝ) 1, |fderiv ℝ ψ (y+t • v) v-l-t*b| ≤ B) :
    |ψ (y+v)-ψ y-l-1/2*b| ≤ B := by
  have d₁ (z : E) : HasFDerivAt ψ (fderiv ℝ ψ z) z := (sψ.differentiable (by simp) z).hasFDerivAt
  let k (t : ℝ) : ℝ := ψ (y+t • v)-ψ y-t*l-t^2/2*b
  have dk (t : ℝ) : HasDerivAt k (fderiv ℝ ψ (y+t • v) v-l-t*b) t := by
    have a : HasDerivAt (fun t : ℝ => y+t • v) v t := by simpa using ((hasDerivAt_id t).smul_const v).const_add y
    have b' : HasDerivAt (fun t : ℝ => ψ (y+t • v)) (fderiv ℝ ψ (y+t • v) v) t := (d₁ (y+t • v)).comp_hasDerivAt t a
    have c : HasDerivAt (fun t : ℝ => t*l) l t := by simpa using (hasDerivAt_id t).mul_const l
    have d : HasDerivAt (fun t : ℝ => t^2/2*b) (t*b) t := by
      have := (((hasDerivAt_id t).pow 2).div_const 2).mul_const b
      simp only [id] at this
      refine this.congr_deriv ?_
      push_cast; ring
    exact ((b'.sub_const _).sub c).sub d
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := k) (C := B) (fun t _ => (dk t).hasDerivWithinAt) h
  have k0 : k 0 = 0 := by simp [k]
  have k1 : k 1 = ψ (y+v)-ψ y-l-1/2*b := by simp only [k, one_smul]; ring
  rwa [k0, k1, sub_zero, Real.norm_eq_abs] at this

theorem taylor_unif {ψ : E → ℝ} (sψ : ContDiff ℝ ∞ ψ) (cψ : HasCompactSupport ψ) {ε : ℝ} (ε0 : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ y v, ‖v‖ ≤ δ →
    |ψ (y+v)-ψ y-fderiv ℝ ψ y v-1/2*hess ψ y v v| ≤ ε*‖v‖^2 := by
  obtain ⟨δ, δ0, hδ⟩ := grad_unif sψ cψ ε0
  refine ⟨δ, δ0, fun y v hv => taylor_line sψ y v fun t ht => ?_⟩
  have n : ‖t • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    nlinarith [norm_nonneg v, ht.2]
  have a := hδ y (t • v) v (n.trans hv)
  have e : hess ψ y (t • v) v = t*hess ψ y v v := by rw [map_smul]; rfl
  rw [e] at a
  refine a.trans ?_
  calc ε*‖t • v‖*‖v‖ ≤ ε*‖v‖*‖v‖ := by gcongr
    _ = _ := by ring

variable [MeasurableSpace E] [BorelSpace E]

/-- The mean of a function with an expansion of order two. -/
theorem mean_two {m : ℝ} (hm : ∀ a c : E, ∫ ζ : E, bell (‖ζ‖^2)*(⟪ζ, a⟫*⟪ζ, c⟫) = m*⟪a, c⟫) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {R : ℝ} (hR : 29 ≤ R) {g u : E → ℝ} (cg : Continuous g) (cu : Continuous u) (goff : ∀ ζ, R < ‖ζ‖ → g ζ = 0) {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1)
    (hg : ∀ ζ, |g ζ-bell (‖ζ‖^2)| ≤ δ) (L : E →L[ℝ] ℝ) (β : E →L[ℝ] E →L[ℝ] ℝ) {B M : ℝ} (hB : ∀ ζ, ‖ζ‖ ≤ R → |β ζ ζ| ≤ B)
    (hM : ∀ ζ, ‖ζ‖ ≤ R → |u ζ-L ζ-β ζ ζ| ≤ M) :
    |(∫ ζ, g ζ*u ζ)-(L (∫ ζ, g ζ • ζ)+m*∑ k, β (b k) (b k))| ≤ (2*M+δ*B)*volume.real (closedBall (0 : E) R) := by
  have g₂ (ζ : E) : |g ζ| ≤ 2 := by
    have a := abs_le.mp ((hg ζ).trans δ1)
    have b := bell_nonneg (‖ζ‖^2)
    have c := bell_le (‖ζ‖^2)
    rw [abs_le]; constructor <;> linarith [a.1, a.2]
  have ci {u : E → ℝ} (cu : Continuous u) (off : ∀ ζ, R < ‖ζ‖ → u ζ = 0) : Integrable u :=
    cu.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : E) R) fun ζ hζ => off ζ (by simpa using hζ))
  have cβ : Continuous fun ζ => β ζ ζ := β.continuous.clm_apply continuous_id
  have cc : Continuous fun ζ : E => bell (‖ζ‖^2) := bell_cont
  have coff (ζ : E) (hζ : R < ‖ζ‖) : bell (‖ζ‖^2) = 0 := bell_off (hR.trans hζ.le)
  have i₁ : Integrable fun ζ => g ζ*u ζ := ci (cg.mul cu) fun ζ hζ => by rw [goff ζ hζ, zero_mul]
  have i₂ : Integrable fun ζ => g ζ*L ζ := ci (cg.mul L.continuous) fun ζ hζ => by rw [goff ζ hζ, zero_mul]
  have i₃ : Integrable fun ζ => bell (‖ζ‖^2)*β ζ ζ := ci (cc.mul cβ) fun ζ hζ => by rw [coff ζ hζ, zero_mul]
  have e₂ : ∫ ζ, g ζ*L ζ = L (∫ ζ, g ζ • ζ) := by
    have ig : Integrable fun ζ => g ζ • ζ :=
      (cg.smul continuous_id).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : E) R) fun ζ hζ => by
        rw [mem_closedBall_zero_iff, not_le] at hζ
        change g ζ • ζ = 0
        rw [goff ζ hζ, zero_smul])
    rw [← L.integral_comp_comm ig]
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    simp only [map_smul, smul_eq_mul]
  rw [← e₂, ← bell_trace hm b β, ← integral_add i₂ i₃, ← integral_sub (f := fun ζ => g ζ*u ζ) (g := fun ζ => g ζ*L ζ+bell (‖ζ‖^2)*β ζ ζ) i₁ (i₂.add i₃),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : E) R) fun ζ hζ => by
      rw [mem_closedBall_zero_iff, not_le] at hζ
      rw [goff ζ hζ, coff ζ hζ]; ring, ← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun ζ hζ => ?_
  rw [mem_closedBall_zero_iff] at hζ
  have e : g ζ*u ζ-(g ζ*L ζ+bell (‖ζ‖^2)*β ζ ζ) = g ζ*(u ζ-L ζ-β ζ ζ)+(g ζ-bell (‖ζ‖^2))*β ζ ζ := by ring
  rw [e, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  gcongr
  exacts [g₂ ζ, hM ζ hζ, hg ζ, hB ζ hζ]

/-- The mean change of a test function along a step. -/
theorem mean_change {m : ℝ} (hm : ∀ a c : E, ∫ ζ : E, bell (‖ζ‖^2)*(⟪ζ, a⟫*⟪ζ, c⟫) = m*⟪a, c⟫) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {R : ℝ} (hR : 29 ≤ R) {ψ : E → ℝ} (sψ : ContDiff ℝ ∞ ψ) (cψ : HasCompactSupport ψ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ (g : E → ℝ) (T : E →L[ℝ] E) (y : E) (h : ℝ), Continuous g → (∀ ζ, R < ‖ζ‖ → g ζ = 0) → (∀ ζ, |g ζ-bell (‖ζ‖^2)| ≤ δ) →
      ‖T‖ ≤ 2 → 0 < h → h ≤ δ → ‖∫ ζ, g ζ • ζ‖ ≤ δ*h →
        |(∫ ζ, g ζ*(ψ (y+h • T ζ)-ψ y))-h^2*(m/2*∑ k, hess ψ y (T (b k)) (T (b k)))| ≤ ε*h^2 := by
  have R0 : 0 < R := by linarith
  obtain ⟨D, D0, hF, hD⟩ := jet_bound sψ cψ
  let v := volume.real (closedBall (0 : E) R)
  have v0 : 0 ≤ v := measureReal_nonneg
  let K := 2*D+(D*(2*R^2)+8*R^2)*v
  have K0 : 0 ≤ K := by positivity
  let ε₁ := min 1 (ε/(K+1))
  have ε₁0 : 0 < ε₁ := lt_min one_pos (by positivity)
  obtain ⟨δ, δ0, hδ⟩ := taylor_unif sψ cψ ε₁0
  refine ⟨min ε₁ (δ/(2*R)), lt_min ε₁0 (by positivity), fun g T y h cg goff hg nT h0 hh me => ?_⟩
  have hh' : h*(2*R) ≤ δ := by
    have := hh.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have nT' (ζ : E) (hζ : ‖ζ‖ ≤ R) : ‖T ζ‖ ≤ 2*R := (T.le_of_opNorm_le nT ζ).trans (by gcongr)
  let L : E →L[ℝ] ℝ := h • (fderiv ℝ ψ y).comp T
  let β : E →L[ℝ] E →L[ℝ] ℝ := (h^2/2) • (hess ψ y).bilinearComp T T
  have eL (ζ : E) : L ζ = h*fderiv ℝ ψ y (T ζ) := rfl
  have eβ (ζ : E) : β ζ ζ = h^2/2*hess ψ y (T ζ) (T ζ) := rfl
  have main := mean_two hm b hR cg (u := fun ζ => ψ (y+h • T ζ)-ψ y) ((sψ.continuous.comp (by fun_prop)).sub continuous_const) goff ε₁0.le (min_le_left _ _)
    (fun ζ => (hg ζ).trans (min_le_left _ _)) L β (B := h^2*(D*(2*R^2))) (M := ε₁*(h*(2*R))^2) (fun ζ hζ => ?_) fun ζ hζ => ?_
  · have l : |L (∫ ζ, g ζ • ζ)| ≤ h^2*ε₁*(2*D) := by
      rw [eL, abs_mul, abs_of_pos h0]
      calc _ ≤ h*(D*(2*(ε₁*h))) := by
            gcongr
            refine (hF y _).trans ?_
            gcongr
            refine (T.le_of_opNorm_le nT _).trans ?_
            gcongr
            exact me.trans (by gcongr; exact min_le_left _ _)
        _ = _ := by ring
    have e₃ : m*∑ k, β (b k) (b k) = h^2*(m/2*∑ k, hess ψ y (T (b k)) (T (b k))) := by
      simp only [eβ, ← Finset.mul_sum]; ring
    rw [e₃] at main
    have r := abs_le.mp main
    have l := abs_le.mp l
    have fin : ε₁*K ≤ ε := by
      have : ε₁*(K+1) ≤ ε := by rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
      linarith
    have fin' := mul_le_mul_of_nonneg_left fin (sq_nonneg h)
    have ek : h^2*(ε₁*K) = (2*(ε₁*(h*(2*R))^2)+ε₁*(h^2*(D*(2*R^2))))*v+h^2*ε₁*(2*D) := by simp only [K]; ring
    rw [ek] at fin'
    change _ ≤ _ ∧ _ ≤ _*v at r
    rw [abs_le]
    constructor <;> linarith [r.1, r.2, l.1, l.2]
  · rw [eβ, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h^2/2)]
    have n := nT' ζ hζ
    calc _ ≤ h^2/2*(D*(2*R)*(2*R)) := by
          gcongr
          exact (hD y _).trans (by gcongr)
      _ = _ := by ring
  · have n := nT' ζ hζ
    have nh : ‖h • T ζ‖ ≤ h*(2*R) := by rw [norm_smul, Real.norm_of_nonneg h0.le]; gcongr
    have t := hδ y (h • T ζ) (nh.trans hh')
    have s : hess ψ y (h • T ζ) (h • T ζ) = h*(h*hess ψ y (T ζ) (T ζ)) := by rw [map_smul, map_smul]; rfl
    have l : fderiv ℝ ψ y (h • T ζ) = h*fderiv ℝ ψ y (T ζ) := by rw [map_smul]; rfl
    rw [s, l] at t
    rw [eL, eβ]
    have e : h^2/2*hess ψ y (T ζ) (T ζ) = 1/2*(h*(h*hess ψ y (T ζ) (T ζ))) := by ring
    rw [e]
    exact t.trans (by gcongr)
end
end HarmonicMaps
