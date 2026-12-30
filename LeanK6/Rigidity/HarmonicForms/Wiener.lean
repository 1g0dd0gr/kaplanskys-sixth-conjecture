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

public import LeanK6.Rigidity.HarmonicForms.Local
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Distribution.FourierMultiplier

@[expose] public section

set_option autoImplicit false

/-! §4.1. Weighted integral norms of Schwartz functions, which are
submultiplicative for the convolution and control the derivatives of the
Fourier transform. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set MeasureTheory
open scoped RealInnerProductSpace ContDiff SchwartzMap FourierTransform Convolution LineDeriv

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- The weighted integral norm. -/
def wt (θ : ℝ) (k : ℕ) (f : 𝓢(W,ℂ)) : ℝ := ∫ ξ, (1+θ*‖ξ‖)^k*‖f ξ‖

theorem wt_integrable {θ : ℝ} (k : ℕ) (f : 𝓢(W,ℂ)) :
    Integrable fun ξ => (1+θ*‖ξ‖)^k*‖f ξ‖ := by
  have e : (fun ξ => (1+θ*‖ξ‖)^k*‖f ξ‖) = fun ξ => ∑ m ∈ Finset.range (k+1),
      θ^m*(k.choose m)*(‖ξ‖^m*‖f ξ‖) := by
    funext ξ
    rw [add_comm,add_pow,Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow,mul_pow]; ring
  rw [e]
  exact integrable_finsetSum _ fun m _ => (f.integrable_pow_mul volume m).const_mul _

theorem weight_pos {θ : ℝ} (hθ : 0 ≤ θ) (k : ℕ) (ξ : W) : 0 ≤ (1+θ*‖ξ‖)^k := by positivity

theorem wt_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (k : ℕ) (f : 𝓢(W,ℂ)) : 0 ≤ wt θ k f :=
  integral_nonneg fun ξ => mul_nonneg (weight_pos hθ k ξ) (norm_nonneg _)

theorem wt_le {θ : ℝ} (hθ : 0 ≤ θ) (k : ℕ) {f g : 𝓢(W,ℂ)} {c : ℝ} (h : ∀ ξ, ‖f ξ‖ ≤ c*‖g ξ‖) :
    wt θ k f ≤ c*wt θ k g := by
  rw [wt,wt,← integral_const_mul]
  refine integral_mono (wt_integrable k f) ((wt_integrable k g).const_mul c) fun ξ => ?_
  calc (1+θ*‖ξ‖)^k*‖f ξ‖ ≤ (1+θ*‖ξ‖)^k*(c*‖g ξ‖) :=
        mul_le_mul_of_nonneg_left (h ξ) (weight_pos hθ k ξ)
    _ = _ := by ring

theorem wt_sum {θ : ℝ} (hθ : 0 ≤ θ) (k : ℕ) {ι : Type*} (s : Finset ι) (f : ι → 𝓢(W,ℂ)) :
    wt θ k (∑ i ∈ s, f i) ≤ ∑ i ∈ s, wt θ k (f i) := by
  simp only [wt]
  rw [← integral_finsetSum _ fun i _ => wt_integrable k (f i)]
  refine integral_mono (wt_integrable k _) (integrable_finsetSum _ fun i _ =>
    wt_integrable k (f i)) fun ξ => ?_
  have e : (∑ i ∈ s, f i) ξ = ∑ i ∈ s, f i ξ := by simp
  beta_reduce
  rw [e,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (weight_pos hθ k ξ)

/-- The weights are submultiplicative. -/
theorem weight_mul {θ : ℝ} (hθ : 0 ≤ θ) (k : ℕ) (ξ η : W) :
    (1+θ*‖ξ‖)^k ≤ (1+θ*‖η‖)^k*(1+θ*‖ξ-η‖)^k := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  have h₁ : ‖ξ‖ ≤ ‖η‖+‖ξ-η‖ := by
    calc ‖ξ‖ = ‖η+(ξ-η)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  have h₂ : θ*‖ξ‖ ≤ θ*‖η‖+θ*‖ξ-η‖ := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left h₁ hθ
  have h₃ : 0 ≤ (θ*‖η‖)*(θ*‖ξ-η‖) := by positivity
  nlinarith

/-- The convolution of two Schwartz functions. -/
abbrev conv (f g : 𝓢(W,ℂ)) : 𝓢(W,ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g

theorem fourier_conv (f g : 𝓢(W,ℂ)) (x : W) : 𝓕 (conv f g) x = 𝓕 f x*𝓕 g x := by
  rw [conv,SchwartzMap.fourier_convolution,SchwartzMap.pairing_apply_apply]; rfl

theorem wt_conv {θ : ℝ} (hθ : 0 ≤ θ) (k : ℕ) (f g : 𝓢(W,ℂ)) :
    wt θ k (conv f g) ≤ wt θ k f*wt θ k g := by
  have i₁ := wt_integrable (θ := θ) k f
  have i₂ := wt_integrable (θ := θ) k g
  have e := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) i₁ i₂
  have e' : wt θ k f*wt θ k g = ∫ ξ, ((fun ξ => (1+θ*‖ξ‖)^k*‖f ξ‖)
      ⋆[ContinuousLinearMap.mul ℝ ℝ] fun ξ => (1+θ*‖ξ‖)^k*‖g ξ‖) ξ := by
    rw [e]; rfl
  rw [e',wt]
  have ic := i₁.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) i₂
  refine integral_mono_ae (wt_integrable k _) ic ?_
  have ex := i₁.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) i₂
  filter_upwards [ex] with ξ hξ
  rw [conv,SchwartzMap.convolution_apply]
  simp only [convolution_def]
  have b : ‖∫ η, ContinuousLinearMap.mul ℂ ℂ (f η) (g (ξ-η))‖ ≤ ∫ η, ‖f η‖*‖g (ξ-η)‖ := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    exact integral_congr_ae (Eventually.of_forall fun η => by
      simp only [ContinuousLinearMap.mul_apply',norm_mul])
  calc (1+θ*‖ξ‖)^k*‖∫ η, ContinuousLinearMap.mul ℂ ℂ (f η) (g (ξ-η))‖
      ≤ (1+θ*‖ξ‖)^k*∫ η, ‖f η‖*‖g (ξ-η)‖ :=
        mul_le_mul_of_nonneg_left b (weight_pos hθ k ξ)
    _ = ∫ η, (1+θ*‖ξ‖)^k*(‖f η‖*‖g (ξ-η)‖) := (integral_const_mul _ _).symm
    _ ≤ ∫ η, ContinuousLinearMap.mul ℝ ℝ ((1+θ*‖η‖)^k*‖f η‖) ((1+θ*‖ξ-η‖)^k*‖g (ξ-η)‖) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun η => ?_) hξ
          (Eventually.of_forall fun η => ?_)
        · exact mul_nonneg (weight_pos hθ k ξ) (by positivity)
        · beta_reduce
          rw [ContinuousLinearMap.mul_apply']
          calc (1+θ*‖ξ‖)^k*(‖f η‖*‖g (ξ-η)‖)
              ≤ ((1+θ*‖η‖)^k*(1+θ*‖ξ-η‖)^k)*(‖f η‖*‖g (ξ-η)‖) :=
                mul_le_mul_of_nonneg_right (weight_mul hθ k ξ η) (by positivity)
            _ = _ := by ring

theorem weight_convex {θ : ℝ} (hθ : 0 ≤ θ) (h1 : θ ≤ 1) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1+θ*r)^k ≤ 1+θ*(1+r)^k := by
  have main : (1+θ*r)^k ≤ 1-θ+θ*(1+r)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have p : 1 ≤ (1+r)^k := one_le_pow₀ (by linarith)
      have q : 0 ≤ 1+θ*r := by positivity
      calc (1+θ*r)^(k+1) = (1+θ*r)^k*(1+θ*r) := pow_succ _ _
        _ ≤ (1-θ+θ*(1+r)^k)*(1+θ*r) := mul_le_mul_of_nonneg_right ih q
        _ = 1-θ+θ*(1+r)^(k+1)-θ*r*(1-θ)*((1+r)^k-1) := by ring
        _ ≤ _ := by
          have : 0 ≤ θ*r*(1-θ)*((1+r)^k-1) :=
            mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
          linarith
  linarith

theorem wt_small {θ : ℝ} (hθ : 0 ≤ θ) (h1 : θ ≤ 1) (k : ℕ) (f : 𝓢(W,ℂ)) :
    wt θ k f ≤ wt 0 0 f+θ*wt 1 k f := by
  have e : wt 0 0 f+θ*wt 1 k f = ∫ ξ, ((1+0*‖ξ‖)^0*‖f ξ‖+θ*((1+1*‖ξ‖)^k*‖f ξ‖)) := by
    rw [integral_add (wt_integrable 0 f) ((wt_integrable k f).const_mul θ),integral_const_mul]
    rfl
  rw [e,wt]
  refine integral_mono (wt_integrable k f)
    ((wt_integrable 0 f).add ((wt_integrable k f).const_mul θ)) fun ξ => ?_
  have h := mul_le_mul_of_nonneg_right (weight_convex hθ h1 k (norm_nonneg ξ)) (norm_nonneg (f ξ))
  change (1+θ*‖ξ‖)^k*‖f ξ‖ ≤ (1+0*‖ξ‖)^0*‖f ξ‖+θ*((1+1*‖ξ‖)^k*‖f ξ‖)
  refine h.trans (le_of_eq ?_)
  rw [pow_zero,one_mul]; ring

/-- The derivatives of a Fourier transform. -/
theorem wt_sup {θ : ℝ} (hθ : 0 < θ) (h1 : θ ≤ 1) (k : ℕ) (f : 𝓢(W,ℂ)) (x : W) :
    ‖iteratedFDeriv ℝ k (𝓕 f : 𝓢(W,ℂ)) x‖ ≤ (2*Real.pi)^k*(k+1)*θ⁻¹^k*wt θ k f := by
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := ⊤) (N := 0) (f := (f : W → ℂ))
    (f.smooth 0) (fun i n _ _ => f.integrable_pow_mul_iteratedFDeriv volume i n)
    (k := k) (n := 0) le_top le_rfl x
  rw [pow_zero,one_mul,pow_zero,mul_one] at h
  refine h.trans ?_
  rw [mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have each : ∀ p ∈ Finset.range (k+1) ×ˢ Finset.range (0+1),
      ∫ v, ‖v‖^p.1*‖iteratedFDeriv ℝ p.2 (f : W → ℂ) v‖ ≤ θ⁻¹^k*wt θ k f := by
    rintro ⟨i,n⟩ hp
    obtain ⟨hi,hn⟩ := Finset.mem_product.mp hp
    have n0 : n = 0 := by simpa using hn
    have ik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    subst n0
    rw [wt,← integral_const_mul]
    refine integral_mono (f.integrable_pow_mul_iteratedFDeriv volume i 0)
      ((wt_integrable k f).const_mul _) fun v => ?_
    beta_reduce
    rw [norm_iteratedFDeriv_zero,← mul_assoc,← mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have t1 : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ).mpr h1
    have e : θ⁻¹*(1+θ*‖v‖) = θ⁻¹+‖v‖ := by field_simp
    rw [e]
    calc ‖v‖^i ≤ (θ⁻¹+‖v‖)^i := by gcongr; linarith [norm_nonneg v]
      _ ≤ (θ⁻¹+‖v‖)^k := pow_le_pow_right₀ (by linarith [norm_nonneg v]) ik
  refine (Finset.sum_le_sum each).trans (le_of_eq ?_)
  rw [Finset.sum_const,Finset.card_product,Finset.card_range,Finset.card_range,nsmul_eq_mul]
  push_cast; ring

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
