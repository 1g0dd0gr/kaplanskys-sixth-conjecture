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

public import LeanK6.Rigidity.HarmonicForms.Wiener
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

set_option autoImplicit false

/-! §4.1. The equation with a large constant for coefficients which are
close to constant, solved by a series of Schwartz functions. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set MeasureTheory
open scoped RealInnerProductSpace ContDiff SchwartzMap FourierTransform LineDeriv

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The multiplier of the inverse of the operator with constant coefficients. -/
def den (t : ℝ) (ξ : W) : ℝ := (t+(2*Real.pi)^2*‖ξ‖^2)⁻¹

theorem den_pos {t : ℝ} (ht : 0 < t) (ξ : W) : 0 < t+(2*Real.pi)^2*‖ξ‖^2 := by positivity

theorem den_growth {t : ℝ} (ht : 0 < t) : (den t : W → ℝ).HasTemperateGrowth := by
  set s := 2*Real.pi/√t
  have e : (den t : W → ℝ) = fun ξ => t⁻¹*(((fun x : W => (1+‖x‖^2)^(-1 : ℝ)) ∘
      (s • ContinuousLinearMap.id ℝ W : W →L[ℝ] W)) ξ) := by
    funext ξ
    have h₁ : ‖(s • ContinuousLinearMap.id ℝ W : W →L[ℝ] W) ξ‖^2 = (2*Real.pi)^2/t*‖ξ‖^2 := by
      change ‖s • ξ‖^2 = _
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt ht.le]
    rw [Function.comp_apply,h₁,Real.rpow_neg_one,den,← mul_inv]
    congr 1
    field_simp
  rw [e]
  exact (Function.HasTemperateGrowth.const t⁻¹).mul
    ((Function.hasTemperateGrowth_one_add_norm_sq_rpow W (-1)).comp
      (s • ContinuousLinearMap.id ℝ W : W →L[ℝ] W).hasTemperateGrowth)

/-- The multiplier of the second derivatives of the solution. -/
def sec (t : ℝ) (v v' ξ : W) : ℝ := -((2*Real.pi)^2*(⟪ξ,v⟫*⟪ξ,v'⟫))*den t ξ

theorem sec_growth {t : ℝ} (ht : 0 < t) (v v' : W) : (sec t v v').HasTemperateGrowth := by
  have h : (fun ξ : W => -((2*Real.pi)^2*(⟪ξ,v⟫*⟪ξ,v'⟫))).HasTemperateGrowth := by fun_prop
  exact h.mul (den_growth ht)

theorem sec_le {t : ℝ} (ht : 0 < t) {v v' : W} (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1) (ξ : W) :
    |sec t v v' ξ| ≤ 1 := by
  have p := den_pos ht ξ
  rw [sec,den,abs_mul,abs_neg,abs_inv,abs_of_pos p,← div_eq_mul_inv,div_le_one p,abs_mul,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (2*Real.pi)^2)]
  have h₁ : |⟪ξ,v⟫| ≤ ‖ξ‖ := by simpa [hv] using abs_real_inner_le_norm ξ v
  have h₂ : |⟪ξ,v'⟫| ≤ ‖ξ‖ := by simpa [hv'] using abs_real_inner_le_norm ξ v'
  have h₃ : |⟪ξ,v⟫| * |⟪ξ,v'⟫| ≤ ‖ξ‖^2 := by
    rw [sq]; exact mul_le_mul h₁ h₂ (abs_nonneg _) (norm_nonneg _)
  have : (2*Real.pi)^2*(|⟪ξ,v⟫| * |⟪ξ,v'⟫|) ≤ (2*Real.pi)^2*‖ξ‖^2 := by gcongr
  linarith

variable [MeasurableSpace W] [BorelSpace W]

theorem hess_schwartz (u : 𝓢(W,ℂ)) (x v v' : W) : hess u x v v' = (∂_{v} (∂_{v'} u) : 𝓢(W,ℂ)) x := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have e : ((∂_{v'} u : 𝓢(W,ℂ)) : W → ℂ) = fun y => fderiv ℝ u y v' := funext fun y =>
    SchwartzMap.lineDerivOp_apply_eq_fderiv v' u y
  rw [e]
  have d : HasFDerivAt (fderiv ℝ u) (hess u x) x :=
    (((u.smooth 2).contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by simp)).hasFDerivAt
  have := ((ContinuousLinearMap.apply ℝ ℂ v').hasFDerivAt.comp x d).fderiv
  exact (congrArg (fun T => T v) this).symm

/-- The solution of the equation with constant coefficients. -/
def green (t : ℝ) (ψ : 𝓢(W,ℂ)) : 𝓢(W,ℂ) := 𝓕 (SchwartzMap.smulLeftCLM ℂ (den t : W → ℝ) ψ)

theorem hess_green {t : ℝ} (ht : 0 < t) (ψ : 𝓢(W,ℂ)) (x v v' : W) :
    hess (green t ψ) x v v' = 𝓕 (SchwartzMap.smulLeftCLM ℂ (sec t v v') ψ) x := by
  rw [hess_schwartz,green,SchwartzMap.lineDerivOp_fourier_eq,SchwartzMap.lineDerivOp_fourier_eq]
  refine congrArg (fun f : 𝓢(W,ℂ) => 𝓕 f x) (SchwartzMap.ext fun ξ => ?_)
  have g₁ : (fun ξ : W => ⟪ξ,v⟫).HasTemperateGrowth := by fun_prop
  have g₂ : (fun ξ : W => ⟪ξ,v'⟫).HasTemperateGrowth := by fun_prop
  rw [smul_apply,SchwartzMap.smulLeftCLM_apply_apply g₁,smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply g₂,SchwartzMap.smulLeftCLM_apply_apply (den_growth ht),
    SchwartzMap.smulLeftCLM_apply_apply (sec_growth ht v v'),sec]
  simp only [Complex.real_smul,smul_eq_mul]
  push_cast
  linear_combination ((2*Real.pi)^2*(⟪ξ,v⟫ : ℂ)*(⟪ξ,v'⟫ : ℂ)*(den t ξ : ℂ)*ψ ξ)*Complex.I_sq

theorem green_eq {t : ℝ} (ht : 0 < t) (ψ : 𝓢(W,ℂ)) (x : W) :
    (t : ℂ)*green t ψ x-∑ i, hess (green t ψ) x (stdOrthonormalBasis ℝ W i)
      (stdOrthonormalBasis ℝ W i) = 𝓕 ψ x := by
  set e := stdOrthonormalBasis ℝ W
  have key : ψ = (t : ℂ) • SchwartzMap.smulLeftCLM ℂ (den t : W → ℝ) ψ-
      ∑ i, SchwartzMap.smulLeftCLM ℂ (sec t (e i) (e i)) ψ := by
    refine SchwartzMap.ext fun ξ => ?_
    have h₁ : (∑ i, SchwartzMap.smulLeftCLM ℂ (sec t (e i) (e i)) ψ) ξ =
        ∑ i, (sec t (e i) (e i) ξ : ℂ)*ψ ξ := by
      rw [sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [SchwartzMap.smulLeftCLM_apply_apply (sec_growth ht _ _),Complex.real_smul]
    have h₂ : ∑ i, sec t (e i) (e i) ξ = -((2*Real.pi)^2*‖ξ‖^2)*den t ξ := by
      simp only [sec]
      rw [← Finset.sum_mul,Finset.sum_neg_distrib,← Finset.mul_sum]
      congr 3
      rw [← e.sum_sq_inner_left ξ]
      exact Finset.sum_congr rfl fun i _ => (sq _).symm
    have h₃ : t*den t ξ-∑ i, sec t (e i) (e i) ξ = 1 := by
      rw [h₂,den]
      have := (den_pos ht ξ).ne'
      field_simp
      ring
    rw [sub_apply,h₁,smul_apply,SchwartzMap.smulLeftCLM_apply_apply (den_growth ht),
      ← Finset.sum_mul,Complex.real_smul,smul_eq_mul,← mul_assoc,← sub_mul]
    have h₄ : (t : ℂ)*(den t ξ : ℂ)-∑ i, (sec t (e i) (e i) ξ : ℂ) = 1 := by exact_mod_cast h₃
    rw [h₄,one_mul]
  simp_rw [hess_green ht]
  conv_rhs => rw [key]
  rw [FourierTransform.fourier_sub,FourierTransform.fourier_smul,FourierTransform.fourier_sum,
    sub_apply,smul_apply,sum_apply]
  rfl

/-- One step of the iteration. -/
def step (t : ℝ) (β : Fin (finrank ℝ W) → Fin (finrank ℝ W) → 𝓢(W,ℂ)) (ψ : 𝓢(W,ℂ)) : 𝓢(W,ℂ) :=
  ∑ i, ∑ j, conv (β i j) (SchwartzMap.smulLeftCLM ℂ
    (sec t (stdOrthonormalBasis ℝ W j) (stdOrthonormalBasis ℝ W i)) ψ)

theorem step_wt {t θ : ℝ} (ht : 0 < t) (hθ : 0 ≤ θ) (k : ℕ)
    (β : Fin (finrank ℝ W) → Fin (finrank ℝ W) → 𝓢(W,ℂ)) (ψ : 𝓢(W,ℂ)) :
    wt θ k (step t β ψ) ≤ (∑ i, ∑ j, wt θ k (β i j))*wt θ k ψ := by
  set e := stdOrthonormalBasis ℝ W
  have each : ∀ i j, wt θ k (conv (β i j) (SchwartzMap.smulLeftCLM ℂ (sec t (e j) (e i)) ψ)) ≤
      wt θ k (β i j)*wt θ k ψ := fun i j => by
    refine (wt_conv hθ k _ _).trans (mul_le_mul_of_nonneg_left ?_ (wt_nonneg hθ k _))
    refine (wt_le hθ k (c := 1) fun ξ => ?_).trans (one_mul _).le
    rw [SchwartzMap.smulLeftCLM_apply_apply (sec_growth ht _ _),norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (sec_le ht (e.norm_eq_one j) (e.norm_eq_one i) ξ)
      (norm_nonneg _)
  rw [step,Finset.sum_mul]
  refine (wt_sum hθ k _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  exact (wt_sum hθ k _ _).trans (Finset.sum_le_sum fun j _ => each i j)

/-- The equation with variable coefficients, up to the next step. -/
theorem green_step {t : ℝ} (ht : 0 < t) {b : W → W →L[ℝ] W}
    {β : Fin (finrank ℝ W) → Fin (finrank ℝ W) → 𝓢(W,ℂ)}
    (hβ : ∀ i j x, 𝓕 (β i j) x =
      ((⟪stdOrthonormalBasis ℝ W j,b x (stdOrthonormalBasis ℝ W i)⟫ : ℝ) : ℂ))
    (ψ : 𝓢(W,ℂ)) (x : W) :
    (t : ℂ)*green t ψ x-lapl (fun x => 1+b x) (green t ψ) x = 𝓕 ψ x-𝓕 (step t β ψ) x := by
  set e := stdOrthonormalBasis ℝ W with he
  have h₁ : lapl (fun x => 1+b x) (green t ψ) x =
      ∑ i, hess (green t ψ) x (e i) (e i)+∑ i, hess (green t ψ) x (b x (e i)) (e i) := by
    rw [lapl,tr₂,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change hess (green t ψ) x (e i+b x (e i)) (e i) = _
    rw [map_add]; rfl
  have h₂ : ∑ i, hess (green t ψ) x (b x (e i)) (e i) = 𝓕 (step t β ψ) x := by
    rw [step,FourierTransform.fourier_sum,sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [FourierTransform.fourier_sum,sum_apply]
    conv_lhs => rw [← e.sum_repr' (b x (e i))]
    rw [map_sum,sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,smul_apply,hess_green ht,fourier_conv,hβ i j x,Complex.real_smul]
  rw [h₁,h₂,← green_eq ht ψ x]
  ring

theorem exists_weight {β : Fin (finrank ℝ W) → Fin (finrank ℝ W) → 𝓢(W,ℂ)}
    (small : ∑ i, ∑ j, wt 0 0 (β i j) ≤ 1/4) (k : ℕ) :
    ∃ θ, 0 < θ ∧ θ ≤ 1 ∧ ∑ i, ∑ j, wt θ k (β i j) ≤ 1/2 := by
  set S := ∑ i, ∑ j, wt 1 k (β i j)
  have S0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    wt_nonneg zero_le_one k _
  refine ⟨1/(4*(S+1)),by positivity,?_,?_⟩
  · rw [div_le_one (by positivity)]; linarith
  · set θ := 1/(4*(S+1))
    have θ0 : 0 ≤ θ := by positivity
    have θ1 : θ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    calc ∑ i, ∑ j, wt θ k (β i j) ≤ ∑ i, ∑ j, (wt 0 0 (β i j)+θ*wt 1 k (β i j)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => wt_small θ0 θ1 k _
      _ = ∑ i, ∑ j, wt 0 0 (β i j)+θ*S := by
          simp only [Finset.sum_add_distrib,S,Finset.mul_sum]
      _ ≤ 1/4+1/4 := by
          refine add_le_add small ?_
          rw [one_div_mul_eq_div,div_le_iff₀ (by positivity)]; linarith
      _ = _ := by norm_num

theorem iter_wt {t θ : ℝ} (ht : 0 < t) (hθ : 0 ≤ θ) (k : ℕ)
    {β : Fin (finrank ℝ W) → Fin (finrank ℝ W) → 𝓢(W,ℂ)}
    (half : ∑ i, ∑ j, wt θ k (β i j) ≤ 1/2) (ψ : 𝓢(W,ℂ)) (m : ℕ) :
    wt θ k ((step t β)^[m] ψ) ≤ (1/2)^m*wt θ k ψ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    refine (step_wt ht hθ k β _).trans ?_
    calc _ ≤ 1/2*((1/2)^m*wt θ k ψ) := mul_le_mul half ih (wt_nonneg hθ k _) (by norm_num)
      _ = _ := by rw [pow_succ]; ring

theorem hess_iterated {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (u : W → V) (x v v' : W) :
    hess u x v v' = iteratedFDeriv ℝ 2 u x ![v,v'] := by
  rw [iteratedFDeriv_two_apply]; rfl

/-- The equation for coefficients close to constant. -/
theorem solve_fourier {b : W → W →L[ℝ] W}
    {β : Fin (finrank ℝ W) → Fin (finrank ℝ W) → 𝓢(W,ℂ)}
    (hβ : ∀ i j x, 𝓕 (β i j) x =
      ((⟪stdOrthonormalBasis ℝ W j,b x (stdOrthonormalBasis ℝ W i)⟫ : ℝ) : ℂ))
    (small : ∑ i, ∑ j, wt 0 0 (β i j) ≤ 1/4) {t : ℝ} (ht : 0 < t) {h : W → ℝ}
    (sh : ContDiff ℝ ∞ h) (ch : HasCompactSupport h) : ∃ w : W → ℝ, ContDiff ℝ ∞ w ∧
      (∀ k, ∃ M, Below k univ w M) ∧ ∀ x, t*w x-lapl (fun x => 1+b x) w x = h x := by
  have sc : ContDiff ℝ ∞ fun x => (h x : ℂ) := Complex.ofRealCLM.contDiff.comp sh
  have cc : HasCompactSupport fun x => (h x : ℂ) := ch.comp_left (g := Complex.ofReal) rfl
  let h' : 𝓢(W,ℂ) := cc.toSchwartzMap sc
  let ψ : ℕ → 𝓢(W,ℂ) := fun m => (step t β)^[m] (𝓕⁻ h')
  have ψs : ∀ m, step t β (ψ m) = ψ (m+1) := fun m =>
    (Function.iterate_succ_apply' (step t β) m _).symm
  choose θ θ0 θ1 hθ using exists_weight small
  let u : ℕ → W → ℂ := fun m => green t (ψ m)
  let v : ℕ → ℕ → ℝ := fun k m =>
    (2*Real.pi)^k*(k+1)*(θ k)⁻¹^k*(t⁻¹*((1/2)^m*wt (θ k) k (𝓕⁻ h')))
  have su : ∀ m, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u m) := fun m => (green t (ψ m)).smooth ⊤
  have sv : ∀ k : ℕ, (k : ℕ∞) ≤ ⊤ → Summable (v k) := fun k _ =>
    (((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2 : ℝ) < 1)).mul_right
      _).mul_left _).mul_left _
  have bd : ∀ (k m : ℕ) (x : W), (k : ℕ∞) ≤ ⊤ → ‖iteratedFDeriv ℝ k (u m) x‖ ≤ v k m := by
    intro k m x _
    refine (wt_sup (θ0 k) (θ1 k) k _ x).trans ?_
    have p := θ0 k
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (wt_le p.le k (c := t⁻¹) fun ξ => ?_).trans
      (mul_le_mul_of_nonneg_left (iter_wt ht p.le k (hθ k) _ m) (by positivity))
    rw [SchwartzMap.smulLeftCLM_apply_apply (den_growth ht),norm_smul,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [den,abs_of_pos (inv_pos.mpr (den_pos ht ξ))]
    refine inv_anti₀ ht ?_
    have : 0 ≤ (2*Real.pi)^2*‖ξ‖^2 := by positivity
    linarith
  let w : W → ℂ := fun x => ∑' m, u m x
  have sw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w := contDiff_tsum su sv bd
  have term : ∀ (k : ℕ) x, HasSum (fun m => iteratedFDeriv ℝ k (u m) x) (iteratedFDeriv ℝ k w x) := by
    intro k x
    have s : Summable fun m => iteratedFDeriv ℝ k (u m) x :=
      Summable.of_norm_bounded (sv k le_top) fun m => bd k m x le_top
    have := s.hasSum
    rwa [← iteratedFDeriv_tsum_apply su sv bd (k := k) le_top x] at this
  have bw : ∀ (k : ℕ) x, ‖iteratedFDeriv ℝ k w x‖ ≤ ∑' m, v k m := fun k x => by
    rw [← (term k x).tsum_eq]
    exact tsum_of_norm_bounded (sv k le_top).hasSum fun m => bd k m x le_top
  have hw : ∀ x a a', HasSum (fun m => hess (u m) x a a') (hess w x a a') := fun x a a' => by
    have := (term 2 x).mapL (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => W) ℂ ![a,a'])
    simp only [hess_iterated]
    exact this
  have h0 : ∀ x, HasSum (fun m => u m x) (w x) := fun x => by
    have := (term 0 x).mapL (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => W) ℂ ![])
    simpa using this
  -- the equation
  have eq : ∀ x, (t : ℂ)*w x-lapl (fun x => 1+b x) w x = h x := by
    intro x
    have s₁ : HasSum (fun m => (t : ℂ)*u m x-lapl (fun x => 1+b x) (u m) x)
        ((t : ℂ)*w x-lapl (fun x => 1+b x) w x) := by
      refine ((h0 x).mul_left _).sub ?_
      simp only [lapl,tr₂]
      exact hasSum_sum fun i _ => hw x _ _
    have e : ∀ m, (t : ℂ)*u m x-lapl (fun x => 1+b x) (u m) x = 𝓕 (ψ m) x-𝓕 (ψ (m+1)) x :=
      fun m => by rw [← ψs]; exact green_step ht hβ (ψ m) x
    simp_rw [e] at s₁
    have l₁ := s₁.tendsto_sum_nat
    simp_rw [Finset.sum_range_sub'] at l₁
    have small' : Tendsto (fun m => 𝓕 (ψ m) x) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun m => (1/2)^m*wt 0 0 (𝓕⁻ h')) (fun m => ?_) ?_
      · have h₁ := wt_sup one_pos le_rfl 0 (ψ m) x
        rw [norm_iteratedFDeriv_zero] at h₁
        have h₂ : wt 1 0 (ψ m) = wt 0 0 (ψ m) := by simp [wt]
        have h₃ := iter_wt ht le_rfl 0 (small.trans (by norm_num : (1/4 : ℝ) ≤ 1/2)) (𝓕⁻ h') m
        rw [h₂] at h₁
        refine h₁.trans (le_trans (le_of_eq ?_) h₃)
        simp [ψ]
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
          (by norm_num)).mul_const (wt 0 0 (𝓕⁻ h'))
    have l₂ : Tendsto (fun n => 𝓕 (ψ 0) x-𝓕 (ψ n) x) atTop (𝓝 (𝓕 (ψ 0) x-0)) :=
      small'.const_sub _
    have e₀ : 𝓕 (ψ 0) x = h x := by
      change 𝓕 (𝓕⁻ h') x = _
      rw [FourierTransform.fourier_fourierInv_eq]; rfl
    rw [← e₀,← sub_zero (𝓕 (ψ 0) x)]
    exact tendsto_nhds_unique l₁ l₂
  refine ⟨fun x => (w x).re,Complex.reCLM.contDiff.comp sw,fun k => ?_,fun x => ?_⟩
  · refine ⟨‖Complex.reCLM‖*∑ j ∈ Finset.range (k+1), ∑' m, v j m,?_⟩
    refine Below.map isOpen_univ subset_rfl Complex.reCLM sw.contDiffOn fun j hj x _ => ?_
    refine (bw j x).trans ?_
    have nn : ∀ j, 0 ≤ ∑' m, v j m := fun j => tsum_nonneg fun m =>
      (norm_nonneg _).trans (bd j m 0 le_top)
    exact Finset.single_le_sum (f := fun j => ∑' m, v j m) (fun j _ => nn j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  · have l := Net.lapl_map (V := ℂ) (V' := ℝ) Complex.reCLM (a := fun x => 1+b x) (u := w) (x := x)
      (sw.contDiffAt.of_le (by norm_num))
    have := congrArg Complex.re (eq x)
    rw [Complex.sub_re,Complex.re_ofReal_mul,Complex.ofReal_re] at this
    rw [← this]
    exact congrArg (t*(w x).re-·) l

theorem exists_small (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] : ∃ (J : ℕ) (ε : ℝ), 0 < ε ∧
    ∀ b : W → W →L[ℝ] W, ContDiff ℝ ∞ b → (∀ x, x ∉ closedBall (0 : W) 4 → b x = 0) →
      Below J univ b ε → ∃ β : Fin (finrank ℝ W) → Fin (finrank ℝ W) → 𝓢(W,ℂ),
        (∀ i j x, 𝓕 (β i j) x =
          ((⟪stdOrthonormalBasis ℝ W j,b x (stdOrthonormalBasis ℝ W i)⟫ : ℝ) : ℂ)) ∧
        ∑ i, ∑ j, wt 0 0 (β i j) ≤ 1/4 := by
  set e := stdOrthonormalBasis ℝ W
  let q : Seminorm ℝ 𝓢(W,ℂ) := (normSeminorm ℝ (Lp ℂ 1 (volume : Measure W))).comp
    ((SchwartzMap.toLpCLM ℝ ℂ 1 (volume : Measure W)).comp
      (FourierTransform.fourierInvCLM ℝ 𝓢(W,ℂ))).toLinearMap
  have cq : Continuous q := continuous_norm.comp
    ((SchwartzMap.toLpCLM ℝ ℂ 1 (volume : Measure W)).comp
      (FourierTransform.fourierInvCLM ℝ 𝓢(W,ℂ))).continuous
  have qe : ∀ f : 𝓢(W,ℂ), q f = wt 0 0 (𝓕⁻ f) := fun f => by
    change ‖(𝓕⁻ f).toLp 1 volume‖ = _
    rw [SchwartzMap.norm_toLp_one]; simp [wt]
  obtain ⟨s,C,-,hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ W ℂ) q cq
  let T : Fin (finrank ℝ W) → Fin (finrank ℝ W) → (W →L[ℝ] W) →L[ℝ] ℂ := fun i j =>
    Complex.ofRealCLM.comp ((innerSL ℝ (e j)).comp (ContinuousLinearMap.apply ℝ W (e i)))
  set J := s.sup Prod.snd
  set K := s.sup Prod.fst
  set S := ∑ i, ∑ j, ‖T i j‖
  have S0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    (T i j).opNorm_nonneg
  set ε := 1/(4*(C*4^K*S+1)) with hε
  have C0 : (0 : ℝ) ≤ C := C.2
  have pε : 0 < ε := by positivity
  refine ⟨J,ε,pε,fun b sb zb hb => ?_⟩
  have sf : ∀ i j, ContDiff ℝ ∞ fun x => T i j (b x) := fun i j => (T i j).contDiff.comp sb
  have cf : ∀ i j, HasCompactSupport fun x => T i j (b x) := fun i j =>
    HasCompactSupport.intro (isCompact_closedBall (0 : W) 4) fun x hx => by
      rw [zb x hx,map_zero]
  let f : Fin (finrank ℝ W) → Fin (finrank ℝ W) → 𝓢(W,ℂ) := fun i j =>
    (cf i j).toSchwartzMap (sf i j)
  refine ⟨fun i j => 𝓕⁻ (f i j),fun i j x => ?_,?_⟩
  · rw [FourierTransform.fourier_fourierInv_eq]; rfl
  · have each : ∀ i j, wt 0 0 (𝓕⁻ (f i j)) ≤ C*4^K*ε*‖T i j‖ := by
      intro i j
      rw [← qe]
      refine (hC (f i j)).trans ?_
      change (C : ℝ)*(s.sup (schwartzSeminormFamily ℝ W ℂ)) (f i j) ≤ _
      have b₁ : (s.sup (schwartzSeminormFamily ℝ W ℂ)) (f i j) ≤ 4^K*(‖T i j‖*ε) := by
        refine Seminorm.finset_sup_apply_le (by positivity) fun p hp => ?_
        change SchwartzMap.seminorm ℝ p.1 p.2 (f i j) ≤ _
        refine SchwartzMap.seminorm_le_bound ℝ p.1 p.2 (f i j) (by positivity) fun x => ?_
        have pJ : p.2 ≤ J := Finset.le_sup (f := Prod.snd) hp
        have pK : p.1 ≤ K := Finset.le_sup (f := Prod.fst) hp
        by_cases hx : x ∈ closedBall (0 : W) 4
        · have h₁ : ‖iteratedFDeriv ℝ p.2 (f i j) x‖ ≤ ‖T i j‖*ε :=
            (hb.map isOpen_univ subset_rfl (T i j) sb.contDiffOn) p.2 pJ x (mem_univ x)
          have h₂ : ‖x‖ ≤ 4 := by simpa using hx
          calc ‖x‖^p.1*‖iteratedFDeriv ℝ p.2 (f i j) x‖ ≤ 4^p.1*(‖T i j‖*ε) := by gcongr
            _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) pK)
              (by positivity)
        · have z : (f i j : W → ℂ) =ᶠ[𝓝 x] fun _ => 0 := by
            filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
            change T i j (b y) = 0
            rw [zb y hy,map_zero]
          rw [(z.iteratedFDeriv ℝ p.2).self_of_nhds]
          have : iteratedFDeriv ℝ p.2 (fun _ : W => (0 : ℂ)) x = 0 := by simp
          rw [this,norm_zero,mul_zero]; positivity
      calc (C : ℝ)*(s.sup (schwartzSeminormFamily ℝ W ℂ)) (f i j) ≤ C*(4^K*(‖T i j‖*ε)) := by gcongr
        _ = _ := by ring
    calc ∑ i, ∑ j, wt 0 0 (𝓕⁻ (f i j)) ≤ ∑ i, ∑ j, C*4^K*ε*‖T i j‖ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => each i j
      _ = C*4^K*S*ε := by simp only [← Finset.mul_sum,S]; ring
      _ ≤ 1/4 := by
          rw [hε,mul_one_div,div_le_iff₀ (by positivity)]; linarith

/-- The maximum principle for bounded functions on the whole space. -/
theorem bounded_max {A : W → W →L[ℝ] W} (symm : ∀ x v w, ⟪A x v,w⟫ = ⟪v,A x w⟫)
    (pos : ∀ x v, 0 ≤ ⟪A x v,v⟫) {c : ℝ} (up : ∀ x v, ⟪A x v,v⟫ ≤ c*‖v‖^2) {t : ℝ} (ht : 0 < t)
    {w h : W → ℝ} (sw : ContDiff ℝ 2 w) {B : ℝ} (bw : ∀ x, w x ≤ B)
    (eq : ∀ x, t*w x-lapl A w x = h x) {M : ℝ} (hM : ∀ x, h x ≤ M) (x₀ : W) : t*w x₀ ≤ M := by
  set n : ℝ := (finrank ℝ W : ℝ)
  have key : ∀ ε, 0 < ε → t*w x₀ ≤ M+2*ε*(n*c) := by
    intro ε hε
    let g : W → ℝ := fun x => w x-ε*‖x-x₀‖^2
    have cg : Continuous g := by
      have := sw.continuous
      fun_prop
    have B0 : 0 ≤ (B-w x₀)/ε := div_nonneg (sub_nonneg.mpr (bw x₀)) hε.le
    set R := √((B-w x₀)/ε) with hR
    obtain ⟨x₁,-,mx⟩ := (isCompact_closedBall x₀ R).exists_isMaxOn
      ⟨x₀,mem_closedBall_self (Real.sqrt_nonneg _)⟩ cg.continuousOn
    have g₀ : g x₀ = w x₀ := by simp [g]
    have all : ∀ x, g x ≤ g x₁ := by
      intro x
      by_cases hx : x ∈ closedBall x₀ R
      · exact mx hx
      · refine le_trans ?_ (mx (mem_closedBall_self (Real.sqrt_nonneg _)))
        rw [g₀]
        rw [mem_closedBall,dist_eq_norm,not_le] at hx
        have h₁ : (B-w x₀)/ε ≤ ‖x-x₀‖^2 := by
          rw [← Real.sq_sqrt B0]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hx.le 2
        rw [div_le_iff₀ hε] at h₁
        have h₂ := bw x
        change w x-ε*‖x-x₀‖^2 ≤ w x₀
        linarith
    obtain ⟨ξ,hξ⟩ := exists_frame (symm x₁) (pos x₁)
    have each : ∀ k, hess w x₁ (ξ k) (ξ k) ≤ 2*ε*‖ξ k‖^2 := by
      intro k
      have t₁ := (twice_line (x := x₁) sw.contDiffAt (ξ k)).sub
        ((twice_sq (x₁-x₀) (ξ k)).const_smul ε)
      have m : IsLocalMin (fun s : ℝ => -(w (x₁+s • ξ k)-ε • ‖x₁-x₀+s • ξ k‖^2)) 0 :=
        Eventually.of_forall fun s => by
          have := all (x₁+s • ξ k)
          have e : x₁+s • ξ k-x₀ = x₁-x₀+s • ξ k := by abel
          simp only [g,e] at this
          simp only [zero_smul,add_zero,smul_eq_mul]
          linarith
      have := (t₁.neg.localMin m).2
      rw [smul_eq_mul] at this
      linarith
    have sum : lapl A w x₁ ≤ 2*ε*(n*c) := by
      rw [← hξ.lapl]
      refine (Finset.sum_le_sum fun k _ => each k).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hξ.norm_sum (up x₁)) (by positivity)
    have h₁ := all x₀
    rw [g₀] at h₁
    have h₂ : w x₀ ≤ w x₁ := h₁.trans (by
      change w x₁-ε*‖x₁-x₀‖^2 ≤ w x₁
      have : 0 ≤ ε*‖x₁-x₀‖^2 := by positivity
      linarith)
    have h₃ := eq x₁
    have h₄ := hM x₁
    have h₅ := mul_le_mul_of_nonneg_left h₂ ht.le
    linarith
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds (x := t*w x₀) (f := 𝓝[>] (0 : ℝ)))
    (g := fun ε => M+2*ε*(n*c)) ?_ (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)
  have : Tendsto (fun ε : ℝ => M+2*ε*(n*c)) (𝓝 0) (𝓝 (M+2*0*(n*c))) := by
    refine Continuous.tendsto ?_ 0
    fun_prop
  simp only [mul_zero,zero_mul,add_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- The scalar equations are solvable for coefficients which are close to
constant. -/
theorem solvable_of_small (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] : ∃ (J : ℕ) (ε : ℝ), 0 < ε ∧ ∀ (b : W → W →L[ℝ] W) (Λ : ℝ),
      ContDiff ℝ ∞ b → (∀ x, x ∉ closedBall (0 : W) 4 → b x = 0) → Below J univ b ε →
        Mild (fun x => 1+b x) univ Λ → Solvable fun x => 1+b x := by
  let _ : MeasurableSpace W := borel W
  have : BorelSpace W := ⟨rfl⟩
  obtain ⟨J,ε,pε,h⟩ := exists_small W
  refine ⟨J,ε,pε,fun b Λ sb zb hb mild t ht f sf cf => ?_⟩
  obtain ⟨β,hβ,small⟩ := h b sb zb hb
  obtain ⟨w,sw,bw,eq⟩ := solve_fourier hβ small ht sf cf
  refine ⟨w,sw,bw,eq,fun M hM x => ?_⟩
  obtain ⟨B,hB⟩ := bw 0
  have wB : ∀ x, |w x| ≤ B := fun x => hB.point (mem_univ x)
  have s2 : ContDiff ℝ 2 w := sw.of_le (by norm_num)
  have symm := fun x => mild.symm x (mem_univ x)
  have pos : ∀ x v, 0 ≤ ⟪(1+b x) v,v⟫ := fun x v =>
    le_trans (by positivity) (mild.low x (mem_univ x) v)
  have up := fun x => mild.up x (mem_univ x)
  have h₁ := bounded_max symm pos up ht s2 (fun x => (abs_le.mp (wB x)).2) eq
    (fun x => (abs_le.mp (hM x)).2) x
  have h₂ := bounded_max (w := fun x => -w x) (h := fun x => -f x) symm pos up ht s2.neg
    (B := B) (fun x => by have := (abs_le.mp (wB x)).1; linarith) (fun x => by
      have l := Net.lapl_map (V := ℝ) (V' := ℝ) (-ContinuousLinearMap.id ℝ ℝ)
        (a := fun x => 1+b x) (u := w) (x := x) s2.contDiffAt
      have l' : lapl (fun x => 1+b x) (fun x => -w x) x = -lapl (fun x => 1+b x) w x := l
      rw [l',← eq x]; ring) (M := M)
    (fun x => by have := (abs_le.mp (hM x)).1; linarith) x
  rw [← abs_of_pos ht,← abs_mul,abs_le]
  constructor <;> linarith

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
