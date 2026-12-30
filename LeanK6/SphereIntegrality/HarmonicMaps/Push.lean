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

public import LeanK6.SphereIntegrality.HarmonicMaps.LocalExpansion
public import LeanK6.SphereIntegrality.HarmonicMaps.Maps

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The weak inequality in the limit -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.Net
open scoped ContDiff RealInnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {A : ClosedHermitianForm Γ X} {s : A.Scale} [MeasurableSpace A.E] [BorelSpace A.E]

namespace Walk
variable {p : X} (w : Walk s p)

/-- The integral of a continuous function after a step. -/
theorem push_cont {h : ℝ} (hh : h ∈ Ioo (-w.h₀) w.h₀) {u : A.E → A.E → ℝ} (cu : Continuous fun x : A.E × A.E => u x.1 x.2) :
    ContinuousOn (fun y => ∫ ζ, w.g (h, y, ζ)*u y (y+h • w.τ y ζ)) (ball (0 : A.E) w.r) := by
  refine continuousOn_integral_of_compact_support (isCompact_closedBall (0 : A.E) w.R) ?_ fun y ζ hy hζ => ?_
  · have m : MapsTo (fun x : A.E × A.E => x.1) (ball (0 : A.E) w.r ×ˢ univ) (ball 0 w.r) := fun x hx => (mem_prod.mp hx).1
    have cg : ContinuousOn (fun x : A.E × A.E => w.g (h, x.1, x.2)) (ball (0 : A.E) w.r ×ˢ univ) :=
      ContinuousOn.comp (g := w.g) (f := fun x : A.E × A.E => (h, x.1, x.2)) w.smooth.continuousOn
        (by fun_prop : Continuous fun x : A.E × A.E => (h, x.1, x.2)).continuousOn fun x hx => ⟨hh, m hx, mem_univ _⟩
    have ct : ContinuousOn (fun x : A.E × A.E => w.τ x.1 x.2) (ball (0 : A.E) w.r ×ˢ univ) :=
      (ContinuousOn.comp (g := w.τ) w.sτ.continuousOn continuousOn_fst m).clm_apply continuousOn_snd
    exact cg.mul (cu.comp_continuousOn (continuousOn_fst.prodMk (continuousOn_fst.add (ct.const_smul h))))
  · rw [mem_closedBall_zero_iff, not_le] at hζ
    rw [w.zero h hh y hy ζ hζ.le, zero_mul]

/-- The balance of the steps, against a test function. -/
theorem balance {h : ℝ} (h0 : 0 < h) (hh : h < w.h₀) {ρ₁ ρ : ℝ} (l₁ : ρ₁+2*(h*w.R) ≤ ρ) (l₂ : ρ < w.r) {ψ φ : A.E → ℝ} (cψ : Continuous ψ) (cφ : Continuous φ)
    (off : ∀ y ∉ closedBall (0 : A.E) ρ₁, ψ y = 0) :
    ∫ y in closedBall (0 : A.E) ρ, w.wt y*(ψ y*((∫ ζ, w.g (h, y, ζ)*φ (y+h • w.τ y ζ))-w.tot h y*φ y)) =
      ∫ y in closedBall (0 : A.E) ρ, w.wt y*(φ y*∫ ζ, w.g (h, y, ζ)*(ψ (y+h • w.τ y ζ)-ψ y)) := by
  have hR := w.hR
  have hh' : h ∈ Ioo (-w.h₀) w.h₀ := ⟨by linarith, hh⟩
  have hR0 : 0 ≤ h*w.R := mul_nonneg h0.le (by linarith)
  have sub : closedBall (0 : A.E) ρ ⊆ ball 0 w.r := closedBall_subset_ball l₂
  have cw := w.wt_smooth.continuousOn.mono sub
  have c₁ := (w.push_cont hh' (u := fun _ x => φ x) (by fun_prop)).mono sub
  have c₂ := (w.push_cont hh' (u := fun _ x => ψ x) (by fun_prop)).mono sub
  have ct : ContinuousOn (w.tot h) (closedBall (0 : A.E) ρ) := by
    have := (w.push_cont hh' (u := fun _ _ => 1) continuous_const).mono sub
    simp only [mul_one] at this
    exact this
  have K := isCompact_closedBall (0 : A.E) ρ
  have i₁ : IntegrableOn (fun y => w.wt y*(ψ y*∫ ζ, w.g (h, y, ζ)*φ (y+h • w.τ y ζ))) (closedBall (0 : A.E) ρ) :=
    (cw.mul (cψ.continuousOn.mul c₁)).integrableOn_compact K
  have i₂ : IntegrableOn (fun y => w.wt y*(φ y*∫ ζ, w.g (h, y, ζ)*ψ (y+h • w.τ y ζ))) (closedBall (0 : A.E) ρ) :=
    (cw.mul (cφ.continuousOn.mul c₂)).integrableOn_compact K
  have i₃ : IntegrableOn (fun y => w.wt y*(ψ y*(w.tot h y*φ y))) (closedBall (0 : A.E) ρ) :=
    (cw.mul (cψ.continuousOn.mul (ct.mul cφ.continuousOn))).integrableOn_compact K
  have far {y : A.E} (hy : y ∈ ball (0 : A.E) w.r) (hy' : y ∉ closedBall (0 : A.E) ρ) {ζ : A.E} (hζ : ‖ζ‖ ≤ w.R) : ψ (y+h • w.τ y ζ) = 0 := by
    refine off _ fun m => hy' ?_
    rw [mem_closedBall_zero_iff] at m ⊢
    have n := (w.τ y).le_of_opNorm_le (near_one (w.near y hy)).1 ζ
    have e : y = (y+h • w.τ y ζ)-h • w.τ y ζ := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg h0.le]
    have : h*‖w.τ y ζ‖ ≤ h*(2*w.R) := by gcongr; exact n.trans (by gcongr)
    linarith
  have far' {y : A.E} (hy : y ∉ closedBall (0 : A.E) ρ) : ψ y = 0 := off y fun m => hy (closedBall_subset_closedBall (by linarith) m)
  have red {k : A.E → ℝ} (hk : ∀ y ∈ ball (0 : A.E) w.r, y ∉ closedBall (0 : A.E) ρ → k y = 0) : ∫ y in ball (0 : A.E) w.r, k y = ∫ y in closedBall (0 : A.E) ρ, k y :=
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball sub fun y hy => hk y hy.1 hy.2)
  have S := w.symm h h0 hh ρ₁ (by linarith) (fun y y' => ψ y*φ y') (by fun_prop) fun y y' hy _ => by rw [off y hy, zero_mul]
  rw [red fun y _ hy' => by simp only [far' hy', zero_mul, mul_zero, integral_zero],
    red fun y hy hy' => by
      refine integral_eq_zero_of_ae (.of_forall fun ζ => ?_)
      by_cases hζ : ‖ζ‖ ≤ w.R
      · simp only [far hy hy' hζ, zero_mul, mul_zero, Pi.zero_apply]
      · simp only [w.zero h hh' y hy ζ (not_le.mp hζ).le, zero_mul, mul_zero, Pi.zero_apply]] at S
  have e₁ (y : A.E) : ∫ ζ, dens (cometric A p y)*w.g (h, y, ζ)*(ψ y*φ (y+h • w.τ y ζ)) = w.wt y*(ψ y*∫ ζ, w.g (h, y, ζ)*φ (y+h • w.τ y ζ)) := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ζ => by simp only [wt]; ring)
  have e₂ (y : A.E) : ∫ ζ, dens (cometric A p y)*w.g (h, y, ζ)*(ψ (y+h • w.τ y ζ)*φ y) = w.wt y*(φ y*∫ ζ, w.g (h, y, ζ)*ψ (y+h • w.τ y ζ)) := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ζ => by simp only [wt]; ring)
  simp only [e₁, e₂] at S
  have L : ∫ y in closedBall (0 : A.E) ρ, w.wt y*(ψ y*((∫ ζ, w.g (h, y, ζ)*φ (y+h • w.τ y ζ))-w.tot h y*φ y)) =
      (∫ y in closedBall (0 : A.E) ρ, w.wt y*(ψ y*∫ ζ, w.g (h, y, ζ)*φ (y+h • w.τ y ζ)))-∫ y in closedBall (0 : A.E) ρ, w.wt y*(ψ y*(w.tot h y*φ y)) := by
    rw [← integral_sub i₁ i₃]
    exact integral_congr_ae (.of_forall fun y => by ring)
  have R : ∫ y in closedBall (0 : A.E) ρ, w.wt y*(φ y*∫ ζ, w.g (h, y, ζ)*(ψ (y+h • w.τ y ζ)-ψ y)) =
      (∫ y in closedBall (0 : A.E) ρ, w.wt y*(φ y*∫ ζ, w.g (h, y, ζ)*ψ (y+h • w.τ y ζ)))-∫ y in closedBall (0 : A.E) ρ, w.wt y*(ψ y*(w.tot h y*φ y)) := by
    rw [← integral_sub i₂ i₃]
    refine setIntegral_congr_fun measurableSet_closedBall fun y hy => ?_
    have t : ∫ ζ, w.g (h, y, ζ)*(ψ (y+h • w.τ y ζ)-ψ y) = (∫ ζ, w.g (h, y, ζ)*ψ (y+h • w.τ y ζ))-w.tot h y*ψ y := by
      have a := w.g_int hh' (sub hy) (u := fun ζ => ψ (y+h • w.τ y ζ)) (by fun_prop)
      have b := w.g_int hh' (sub hy) (u := fun _ => ψ y) continuous_const
      simp only [smul_eq_mul] at a b
      rw [tot, ← integral_mul_const, ← integral_sub a b]
      exact integral_congr_ae (.of_forall fun ζ => by ring)
    beta_reduce
    rw [t]; ring
  rw [L, R, S]

set_option maxHeartbeats 600000 in
theorem weak {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ A.E) {ρ : ℝ} (hρ : ρ ≤ w.r/2) {F : Filter ℝ} (ne : F.NeBot) (le : F ≤ 𝓝[>] 0)
    {φ : ℝ → A.E → ℝ} {f : A.E → ℝ} (cφ : ∀ᶠ h in F, Continuous (φ h)) (cf : Continuous f)
    (lim : ∀ η, 0 < η → ∀ᶠ h in F, ∀ y ∈ closedBall (0 : A.E) ρ, |φ h y-f y| ≤ η) {C₃ : ℝ} (C₃0 : 0 ≤ C₃)
    (st : ∀ᶠ h in F, ∀ y ∈ closedBall (0 : A.E) ρ, w.tot h y*φ h y ≤ (∫ ζ, w.g (h, y, ζ)*φ h (y+h • w.τ y ζ))+C₃*h^3) :
    WeakSub volume b w.τ w.wt (ball 0 ρ) f := by
  intro ψ sψ cψ sup pos
  have r0 := w.r0
  have R0 : 0 < w.R := by linarith [w.hR]
  rcases le_or_gt ρ 0 with ρ0 | ρ0
  · have : tsupport ψ = ∅ := subset_empty_iff.mp (sup.trans (ball_eq_empty.mpr ρ0).le)
    refine (integral_eq_zero_of_ae (.of_forall fun z => ?_)).ge
    simp [hess_zero (z := z) (by rw [this]; exact notMem_empty z)]
  obtain ⟨ρ₁, ⟨ρ₁0, ρ₁ρ⟩, h₁⟩ := exists_pos_lt_subset_ball ρ0 (isClosed_tsupport ψ) sup
  have off (y : A.E) (hy : y ∉ closedBall (0 : A.E) ρ₁) : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (ball_subset_closedBall (h₁ h))
  obtain ⟨m, m0, hm⟩ := exists_moment A.E
  have l₂ : ρ < w.r := by linarith
  have sub : closedBall (0 : A.E) ρ ⊆ ball 0 w.r := closedBall_subset_ball l₂
  let S (y : A.E) : ℝ := ∑ k, hess ψ y (w.τ y (b k)) (w.τ y (b k))
  have ch : Continuous fun y => fderiv ℝ (fderiv ℝ ψ) y := ((sψ.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous
  have cS : ContinuousOn S (closedBall (0 : A.E) ρ) := by
    have cτ := w.sτ.continuousOn.mono sub
    refine continuousOn_finsetSum _ fun k _ => ?_
    exact (ch.continuousOn.clm_apply (cτ.clm_apply continuousOn_const)).clm_apply (cτ.clm_apply continuousOn_const)
  have cw := w.wt_smooth.continuousOn.mono sub
  have K := isCompact_closedBall (0 : A.E) ρ
  obtain ⟨W, hW⟩ := K.exists_bound_of_continuousOn cw
  obtain ⟨M, hM⟩ := K.exists_bound_of_continuousOn cf.continuousOn
  obtain ⟨N, hS⟩ := K.exists_bound_of_continuousOn cS
  obtain ⟨Ψ, hΨ⟩ := K.exists_bound_of_continuousOn sψ.continuous.continuousOn
  have z0 : (0 : A.E) ∈ closedBall (0 : A.E) ρ := mem_closedBall_self ρ0.le
  have W0 := (norm_nonneg _).trans (hW 0 z0)
  have M0 := (norm_nonneg _).trans (hM 0 z0)
  have S0 := (norm_nonneg _).trans (hS 0 z0)
  have Ψ0 := (norm_nonneg _).trans (hΨ 0 z0)
  have wp (y : A.E) (hy : y ∈ closedBall (0 : A.E) ρ) : 0 ≤ w.wt y :=
    (dens_pos (cometric_det A p (ball_subset_ball (by linarith [w.room]) (sub hy)))).le
  let v := volume.real (closedBall (0 : A.E) ρ)
  have v0 : 0 ≤ v := measureReal_nonneg
  let I := ∫ y in closedBall (0 : A.E) ρ, w.wt y*(f y*(m/2*S y))
  -- the inequality up to an error
  have key (η : ℝ) (η0 : 0 < η) (η1 : η ≤ 1) : 0 ≤ I+(W*((M+1)+m/2*N)+W*(Ψ*C₃))*v*η := by
    obtain ⟨δ, δ0, hδ⟩ := mean_change hm b w.hR sψ cψ η0
    obtain ⟨C, C0, hC⟩ := w.first
    obtain ⟨h₂, h₂0, hh₂, hme⟩ := w.mean_small δ0
    have hs : ∀ᶠ h in F, 0 < h ∧ h < min (min η δ) (min h₂ (min (δ/(C+1)) ((ρ-ρ₁)/(2*w.R)))) :=
      le (Ioo_mem_nhdsGT (lt_min (lt_min η0 δ0) (lt_min h₂0 (lt_min (by positivity) (div_pos (by linarith) (by positivity))))))
    obtain ⟨h, ⟨h0, hh⟩, hc, hl, hst⟩ := (hs.and (cφ.and ((lim η η0).and st))).exists
    have a₁ := lt_min_iff.mp hh
    have a₂ := lt_min_iff.mp a₁.1
    have a₃ := lt_min_iff.mp a₁.2
    have a₄ := lt_min_iff.mp a₃.2
    have hhh : h < w.h₀ := by linarith [a₃.1, w.h0]
    have hh' : h ∈ Ioo (-w.h₀) w.h₀ := ⟨by linarith, hhh⟩
    have l₁ : ρ₁+2*(h*w.R) ≤ ρ := by have := (lt_div_iff₀ (by positivity)).mp a₄.2; linarith
    have hCh : C*h ≤ δ := by have := (lt_div_iff₀ (by positivity)).mp a₄.1; nlinarith
    have B := w.balance h0 hhh l₁ l₂ sψ.continuous hc off
    have inner (y : A.E) (hy : y ∈ closedBall (0 : A.E) ρ) : |(∫ ζ, w.g (h, y, ζ)*(ψ (y+h • w.τ y ζ)-ψ y))-h^2*(m/2*S y)| ≤ η*h^2 := by
      have hy' : y ∈ closedBall (0 : A.E) (w.r/2) := closedBall_subset_closedBall hρ hy
      refine hδ (fun ζ => w.g (h, y, ζ)) (w.τ y) y h ?_ (fun ζ hζ => w.zero h hh' y (sub hy) ζ hζ.le) (fun ζ => (hC h h0.le (by linarith [a₃.1]) y hy' ζ).trans hCh)
        (near_one (w.near y (sub hy))).1 h0 a₂.2.le (hme h h0 a₃.1 y hy')
      exact continuousOn_univ.mp (w.smooth.continuousOn.comp (by fun_prop : Continuous fun ζ : A.E => (h, y, ζ)).continuousOn fun ζ _ => ⟨hh', sub hy, mem_univ ζ⟩)
    have h3 : h^3 ≤ h^2*η := by nlinarith [sq_nonneg h, a₂.1]
    -- the left side is nearly nonnegative
    have c₁ := (w.push_cont hh' (u := fun _ x => φ h x) (by fun_prop)).mono sub
    have c₂ := (w.push_cont hh' (u := fun y x => ψ x-ψ y) (by fun_prop)).mono sub
    have ct : ContinuousOn (w.tot h) (closedBall (0 : A.E) ρ) := by
      have := (w.push_cont hh' (u := fun _ _ => 1) continuous_const).mono sub
      simp only [mul_one] at this
      exact this
    have low : -(W*(Ψ*(C₃*(h^2*η)))*v) ≤ ∫ y in closedBall (0 : A.E) ρ, w.wt y*(ψ y*((∫ ζ, w.g (h, y, ζ)*φ h (y+h • w.τ y ζ))-w.tot h y*φ h y)) := by
      have e : -(W*(Ψ*(C₃*(h^2*η)))*v) = ∫ y in closedBall (0 : A.E) ρ, -(W*(Ψ*(C₃*(h^2*η)))) := by
        rw [setIntegral_const, smul_eq_mul]; ring
      rw [e]
      refine setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne) ((cw.mul (sψ.continuous.continuousOn.mul (c₁.sub (ct.mul hc.continuousOn)))).integrableOn_compact K)
        measurableSet_closedBall fun y hy => ?_
      have q₁ := hst y hy
      have q₂ := wp y hy
      have q₃ := pos y
      have q₄ := (le_abs_self _).trans (hW y hy)
      have q₅ := (le_abs_self _).trans (hΨ y hy)
      have q₆ : -(C₃*(h^2*η)) ≤ (∫ ζ, w.g (h, y, ζ)*φ h (y+h • w.τ y ζ))-w.tot h y*φ h y := by nlinarith
      have q₇ : 0 ≤ C₃*(h^2*η) := by positivity
      calc -(W*(Ψ*(C₃*(h^2*η)))) ≤ -(w.wt y*(ψ y*(C₃*(h^2*η)))) := by gcongr
        _ = w.wt y*(ψ y*(-(C₃*(h^2*η)))) := by ring
        _ ≤ _ := by gcongr
    have up : ∫ y in closedBall (0 : A.E) ρ, w.wt y*(φ h y*∫ ζ, w.g (h, y, ζ)*(ψ (y+h • w.τ y ζ)-ψ y)) ≤ h^2*I+W*((M+1)+m/2*N)*(h^2*η)*v := by
      have iS : IntegrableOn (fun y => h^2*(w.wt y*(f y*(m/2*S y)))) (closedBall (0 : A.E) ρ) :=
        ((cw.mul (cf.continuousOn.mul (cS.const_mul _))).integrableOn_compact K).const_mul _
      have e : h^2*I+W*((M+1)+m/2*N)*(h^2*η)*v = ∫ y in closedBall (0 : A.E) ρ, (h^2*(w.wt y*(f y*(m/2*S y)))+W*((M+1)+m/2*N)*(h^2*η)) := by
        rw [integral_add iS (integrableOn_const measure_closedBall_lt_top.ne),
          integral_const_mul, setIntegral_const, smul_eq_mul]
        simp only [I, v]; ring
      rw [e]
      refine setIntegral_mono_on ((cw.mul (hc.continuousOn.mul c₂)).integrableOn_compact K)
        (iS.add (integrableOn_const measure_closedBall_lt_top.ne)) measurableSet_closedBall fun y hy => ?_
      have q₁ := inner y hy
      have q₂ := hl y hy
      have q₃ := hS y hy
      have q₄ := hM y hy
      rw [Real.norm_eq_abs] at q₃ q₄
      set J := ∫ ζ, w.g (h, y, ζ)*(ψ (y+h • w.τ y ζ)-ψ y)
      have q₅ : |φ h y| ≤ M+1 := by
        have := abs_sub_abs_le_abs_sub (φ h y) (f y); linarith
      have q₆ : φ h y*J-h^2*(f y*(m/2*S y)) ≤ ((M+1)+m/2*N)*(h^2*η) := by
        have e : φ h y*J-h^2*(f y*(m/2*S y)) = φ h y*(J-h^2*(m/2*S y))+(h^2*(m/2))*((φ h y-f y)*S y) := by ring
        rw [e]
        have t₁ : φ h y*(J-h^2*(m/2*S y)) ≤ (M+1)*(η*h^2) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]; gcongr
        have t₂ : (φ h y-f y)*S y ≤ η*N := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]; gcongr
        have t₃ := mul_le_mul_of_nonneg_left t₂ (by positivity : 0 ≤ h^2*(m/2))
        linarith
      have q₇ : 0 ≤ ((M+1)+m/2*N)*(h^2*η) := by positivity
      have q₈ := (le_abs_self _).trans (hW y hy)
      have q₉ := mul_le_mul_of_nonneg_left q₆ (wp y hy)
      have q₁₀ := mul_le_mul_of_nonneg_right q₈ q₇
      beta_reduce
      linarith
    rw [B] at low
    have t := low.trans up
    have t' : 0 ≤ h^2*(I+(W*((M+1)+m/2*N)+W*(Ψ*C₃))*v*η) := by linarith
    exact nonneg_of_mul_nonneg_right t' (by positivity)
  have I0 : 0 ≤ I := by
    set c := (W*((M+1)+m/2*N)+W*(Ψ*C₃))*v
    have t : Tendsto (fun n : ℕ => I+c*(1/((n : ℝ)+1))) atTop (𝓝 I) := by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c).const_add I
    exact ge_of_tendsto' t fun n => key _ (by positivity) (by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
  have e : I = m/2*∫ z, f z*(S z*w.wt z) := by
    rw [← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : A.E) ρ) fun z hz => ?_]
    · exact integral_congr_ae (.of_forall fun z => by ring)
    · have : S z = 0 := Finset.sum_eq_zero fun k _ => by
        rw [hess_zero fun hs => hz (ball_subset_closedBall (sup hs))]; rfl
      rw [this]; ring
  rw [e] at I0
  exact nonneg_of_mul_nonneg_right I0 (by positivity)
end Walk
end HarmonicMaps
