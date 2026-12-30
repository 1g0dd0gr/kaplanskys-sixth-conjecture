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

public import LeanK6.SphereIntegrality.HarmonicMaps.Thin
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Cutoffs near a set of small Hausdorff measure

A closed set of vanishing Hausdorff measure in codimension one is thin. A
thin set stays thin in a product. -/
noncomputable section
namespace HarmonicMaps
open MeasureTheory Set Filter Topology Metric Module
open scoped ContDiff NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [FiniteDimensional ℂ E] [μ.IsAddHaarMeasure]

/-- One cutoff on a ball of radius `r`. -/
theorem one_cutoff : ∃ C, 0 ≤ C ∧ ∀ (x : E) (r : ℝ), 0 < r → ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧
    (∀ y, 0 ≤ b y ∧ b y ≤ 1) ∧ (∀ y ∈ ball x r, b y = 1) ∧ HasCompactSupport b ∧
      ∫ y, b y ∂μ ≤ C*r^finrank ℝ E ∧ ∫ y, ‖fderiv ℝ b y‖ ∂μ ≤ C*r^finrank ℝ E/r := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  let β : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have sβ : ContDiff ℝ ∞ β := β.contDiff
  let I := ∫ y, β y ∂μ
  let J := ∫ y, ‖fderiv ℝ β y‖ ∂μ
  have I0 : 0 ≤ I := integral_nonneg fun y => β.nonneg
  have J0 : 0 ≤ J := integral_nonneg fun y => norm_nonneg _
  refine ⟨max I J, I0.trans (le_max_left _ _), fun x r r0 => ?_⟩
  let b : E → ℝ := fun y => β (r⁻¹ • (y-x))
  have aff : ContDiff ℝ ∞ (fun y : E => r⁻¹ • (y-x)) := (contDiff_id.sub contDiff_const).const_smul _
  have sb : ContDiff ℝ ∞ b := sβ.comp aff
  have change (f : E → ℝ) : ∫ y, f (r⁻¹ • (y-x)) ∂μ = r^finrank ℝ E*∫ y, f y ∂μ := by
    rw [integral_sub_right_eq_self (fun y => f (r⁻¹ • y)) x, Measure.integral_comp_smul, inv_pow, inv_inv,
      abs_of_nonneg (pow_nonneg r0.le _), smul_eq_mul]
  refine ⟨b, sb, fun y => ⟨β.nonneg, β.le_one⟩, fun y hy => ?_, ?_, ?_, ?_⟩
  · refine β.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg r0.le, inv_mul_le_iff₀ r0]
    have := (mem_ball_iff_norm.mp hy).le
    simpa [β] using this
  · refine HasCompactSupport.intro (isCompact_closedBall x (2*r)) fun y hy => ?_
    refine β.zero_of_le_dist ?_
    rw [mem_closedBall_iff_norm, not_le] at hy
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg r0.le, le_inv_mul_iff₀ r0]
    change r*2 ≤ _
    linarith
  · rw [change β]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have d (y) : ‖fderiv ℝ b y‖ = r⁻¹*‖fderiv ℝ β (r⁻¹ • (y-x))‖ := by
      have h : HasFDerivAt b ((fderiv ℝ β (r⁻¹ • (y-x))).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)) y :=
        ((sβ.differentiable (by simp)) _).hasFDerivAt.comp y
          (((hasFDerivAt_id y).sub_const x).const_smul r⁻¹)
      rw [h.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul, norm_inv,
        Real.norm_of_nonneg r0.le]
    rw [integral_congr_ae (Eventually.of_forall d), integral_const_mul, change fun y => ‖fderiv ℝ β y‖]
    have := mul_le_mul_of_nonneg_right (le_max_right I J) (by positivity : 0 ≤ r^finrank ℝ E*r⁻¹)
    calc _ = J*(r^finrank ℝ E*r⁻¹) := by ring
      _ ≤ _ := this
      _ = _ := by ring

/-- A cover by finitely many balls with small total boundary gives a cutoff. -/
theorem thin_of_cover {T : Set E} {K : Set E} (cK : IsCompact K)
    (h : ∀ ε > 0, ∃ (ι : Type) (s : Finset ι) (x : ι → E) (r : ι → ℝ), (∀ i ∈ s, 0 < r i ∧ r i ≤ 1) ∧
      T ∩ K ⊆ ⋃ i ∈ s, ball (x i) (r i) ∧ ∑ i ∈ s, r i^finrank ℝ E/r i ≤ ε) : Thin μ T K := fun ε ε0 => by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨C, C0, hC⟩ := one_cutoff (E := E) μ
  obtain ⟨ι, s, x, r, hr, cov, small⟩ := h (ε/(C+1)) (by positivity)
  have ex (i : ι) : ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧ (∀ y, 0 ≤ b y ∧ b y ≤ 1) ∧ HasCompactSupport b ∧
      (i ∈ s → (∀ y ∈ ball (x i) (r i), b y = 1) ∧
        ∫ y, b y ∂μ ≤ C*(r i^finrank ℝ E/r i) ∧ ∫ y, ‖fderiv ℝ b y‖ ∂μ ≤ C*(r i^finrank ℝ E/r i)) := by
    by_cases hi : i ∈ s
    · obtain ⟨b, sb, b01, b1, cb, i₁, i₂⟩ := hC (x i) (r i) (hr i hi).1
      refine ⟨b, sb, b01, cb, fun _ => ⟨b1, i₁.trans ?_, i₂.trans_eq (mul_div_assoc _ _ _)⟩⟩
      refine mul_le_mul_of_nonneg_left ?_ C0
      rw [le_div_iff₀ (hr i hi).1]
      exact mul_le_of_le_one_right (pow_nonneg (hr i hi).1.le _) (hr i hi).2
    · exact ⟨fun _ => 0, contDiff_const, fun _ => ⟨le_rfl, zero_le_one⟩, HasCompactSupport.zero, fun h => absurd h hi⟩
  choose b sb b01 cb hb using ex
  let χ : E → ℝ := fun y => ∏ i ∈ s, (1-b i y)
  have sχ : ContDiff ℝ ∞ χ := contDiff_prod fun i _ => contDiff_const.sub (sb i)
  have f01 (i y) : 0 ≤ 1-b i y ∧ 1-b i y ≤ 1 := ⟨by linarith [(b01 i y).2], by linarith [(b01 i y).1]⟩
  have total : C*∑ i ∈ s, r i^finrank ℝ E/r i ≤ ε := by
    calc _ ≤ C*(ε/(C+1)) := mul_le_mul_of_nonneg_left small C0
      _ = ε*(C/(C+1)) := by ring
      _ ≤ ε*1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) ε0.le
      _ = ε := mul_one ε
  have ib (i) : Integrable (b i) μ := (sb i).continuous.integrable_of_hasCompactSupport (cb i)
  have ib' (i) : Integrable (fun y => ‖fderiv ℝ (b i) y‖) μ :=
    (((sb i).continuous_fderiv (by simp)).norm).integrable_of_hasCompactSupport ((cb i).fderiv ℝ).norm
  have cχ := sχ.continuous
  have cχ' : Continuous (fderiv ℝ χ) := sχ.continuous_fderiv (by simp)
  refine ⟨χ, sχ, fun y => ⟨Finset.prod_nonneg fun i _ => (f01 i y).1,
    Finset.prod_le_one₀ (fun i _ => (f01 i y).1) fun i _ => (f01 i y).2⟩, fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨i, hi, m⟩ := mem_iUnion₂.mp (cov hy)
    filter_upwards [isOpen_ball.mem_nhds m] with z hz
    exact Finset.prod_eq_zero hi (by rw [(hb i hi).1 z hz, sub_self])
  · have le (y) : 1-χ y ≤ ∑ i ∈ s, b i y := by
      have : ∀ t : Finset ι, 1-∏ i ∈ t, (1-b i y) ≤ ∑ i ∈ t, b i y := fun t => by
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          have p1 : ∏ i ∈ t, (1-b i y) ≤ 1 := Finset.prod_le_one₀ (fun i _ => (f01 i y).1) fun i _ => (f01 i y).2
          nlinarith [(b01 a y).1]
      exact this s
    calc _ ≤ ∫ y in K, ∑ i ∈ s, b i y ∂μ := by
          refine setIntegral_mono (ContinuousOn.integrableOn_compact cK (by fun_prop)) ?_ le
          exact (integrable_finsetSum s fun i _ => ib i).integrableOn
      _ ≤ ∫ y, ∑ i ∈ s, b i y ∂μ := setIntegral_le_integral (integrable_finsetSum s fun i _ => ib i)
          (Eventually.of_forall fun y => Finset.sum_nonneg fun i _ => (b01 i y).1)
      _ = ∑ i ∈ s, ∫ y, b i y ∂μ := integral_finsetSum s fun i _ => ib i
      _ ≤ ∑ i ∈ s, C*(r i^finrank ℝ E/r i) := Finset.sum_le_sum fun i hi => (hb i hi).2.1
      _ ≤ ε := by rw [← Finset.mul_sum]; exact total
  · have le (y) : ‖fderiv ℝ χ y‖ ≤ ∑ i ∈ s, ‖fderiv ℝ (b i) y‖ := by
      have d := HasFDerivAt.finsetProd (u := s) (x := y) fun i _ =>
        (((sb i).differentiable (by simp)) y).hasFDerivAt.const_sub (1 : ℝ)
      rw [show fderiv ℝ χ y = _ from d.fderiv]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, norm_neg]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ => (f01 j y).1)]
      exact Finset.prod_le_one₀ (fun j _ => (f01 j y).1) fun j _ => (f01 j y).2
    calc _ ≤ ∫ y in K, ∑ i ∈ s, ‖fderiv ℝ (b i) y‖ ∂μ := by
          refine setIntegral_mono (ContinuousOn.integrableOn_compact cK (by fun_prop)) ?_ le
          exact (integrable_finsetSum s fun i _ => ib' i).integrableOn
      _ ≤ ∫ y, ∑ i ∈ s, ‖fderiv ℝ (b i) y‖ ∂μ := setIntegral_le_integral
          (integrable_finsetSum s fun i _ => ib' i)
          (Eventually.of_forall fun y => Finset.sum_nonneg fun i _ => norm_nonneg _)
      _ = ∑ i ∈ s, ∫ y, ‖fderiv ℝ (b i) y‖ ∂μ := integral_finsetSum s fun i _ => ib' i
      _ ≤ ∑ i ∈ s, C*(r i^finrank ℝ E/r i) := Finset.sum_le_sum fun i hi => (hb i hi).2.2
      _ ≤ ε := by rw [← Finset.mul_sum]; exact total

/-- A set of vanishing Hausdorff measure in codimension one is thin. -/
theorem thin_of_hausdorff {T K : Set E} (cK : IsCompact K) (cT : IsCompact (T ∩ K))
    (d0 : 2 ≤ finrank ℝ E) (h : μH[(finrank ℝ E : ℝ)-1] (T ∩ K) = 0) : Thin μ T K := by
  classical
  refine thin_of_cover μ cK fun ε ε0 => ?_
  set d := finrank ℝ E
  have d1 : 0 < (d : ℝ)-1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast d0
    linarith
  -- a countable cover with small sum
  have ex : ∃ t : ℕ → Set E, T ∩ K ⊆ ⋃ n, t n ∧ (∀ n, ediam (t n) ≤ ENNReal.ofReal (1/2)) ∧
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n)^((d : ℝ)-1) < ENNReal.ofReal (ε/2) := by
    rw [Measure.hausdorffMeasure_apply] at h
    have := le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) => ⨅ (t : ℕ → Set E) (_ : T ∩ K ⊆ ⋃ n, t n)
      (_ : ∀ n, ediam (t n) ≤ r), ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n)^((d : ℝ)-1))
      (ENNReal.ofReal (1/2)) (ENNReal.ofReal_pos.mpr (by norm_num))
    rw [h] at this
    have lt := this.trans_lt (ENNReal.ofReal_pos.mpr (half_pos ε0))
    simp only [iInf_lt_iff] at lt
    obtain ⟨t, a, b, c⟩ := lt
    exact ⟨t, a, b, c⟩
  obtain ⟨t, cov, diam, sum⟩ := ex
  -- open balls with slightly larger radii
  have rad (n : ℕ) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ediam (t n) < ENNReal.ofReal r ∧
      r^((d : ℝ)-1) ≤ (ediam (t n)^((d : ℝ)-1)).toReal+ε/2*(1/2)^(n+1) := by
    let a := (ediam (t n)).toReal
    have fin : ediam (t n) ≠ ⊤ := ((diam n).trans_lt ENNReal.ofReal_lt_top).ne
    have a0 : 0 ≤ a := ENNReal.toReal_nonneg
    have a1 : a ≤ 1/2 := ENNReal.toReal_le_of_le_ofReal (by norm_num) (diam n)
    have cont : ContinuousAt (fun r : ℝ => r^((d : ℝ)-1)) a := Real.continuousAt_rpow_const _ _ (Or.inr d1.le)
    have ev := cont.eventually (Iio_mem_nhds (show a^((d : ℝ)-1) < a^((d : ℝ)-1)+ε/2*(1/2)^(n+1) by
      have : 0 < ε/2*(1/2 : ℝ)^(n+1) := by positivity
      linarith))
    have ev' : ∀ᶠ r in 𝓝[>] a, r^((d : ℝ)-1) < a^((d : ℝ)-1)+ε/2*(1/2)^(n+1) ∧ r < 1 :=
      nhdsWithin_le_nhds (ev.and (Iio_mem_nhds (by linarith)))
    obtain ⟨r, ⟨h₁, h₂⟩, h₃⟩ := (ev'.and self_mem_nhdsWithin).exists
    have h₃ : a < r := h₃
    refine ⟨r, a0.trans_lt h₃, h₂.le, ?_, ?_⟩
    · refine (ENNReal.ofReal_toReal fin).symm.trans_lt ?_
      exact (ENNReal.ofReal_lt_ofReal_iff (a0.trans_lt h₃)).mpr h₃
    · rw [← ENNReal.toReal_rpow]; exact h₁.le
  choose r r0 r1 rd rs using rad
  let x (n : ℕ) : E := if h : (t n).Nonempty then h.some else 0
  have inball (n : ℕ) : t n ⊆ ball (x n) (r n) := fun y hy => by
    have ne : (t n).Nonempty := ⟨y, hy⟩
    have xm : x n ∈ t n := by simp only [x, dite_eq_left ne]; exact ne.some_mem
    have := (edist_le_ediam_of_mem hy xm).trans_lt (rd n)
    rw [edist_dist] at this
    exact (ENNReal.ofReal_lt_ofReal_iff (r0 n)).mp this
  let N : Set ℕ := {n | (t n).Nonempty}
  have cov' : T ∩ K ⊆ ⋃ n ∈ N, ball (x n) (r n) := fun y hy => by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (cov hy)
    exact mem_iUnion₂.mpr ⟨n, ⟨y, hn⟩, inball n hn⟩
  obtain ⟨s, sN, fs, hs⟩ := cT.elim_finite_subcover_image (fun n _ => isOpen_ball) cov'
  refine ⟨ℕ, fs.toFinset, x, r, fun i _ => ⟨r0 i, r1 i⟩, by simpa using hs, ?_⟩
  have term (n : ℕ) : r n^d/r n = r n^((d : ℝ)-1) := by
    rw [Real.rpow_sub_one (r0 n).ne', Real.rpow_natCast]
  simp only [term]
  let f (n : ℕ) : ℝ≥0∞ := ⨆ _ : (t n).Nonempty, ediam (t n)^((d : ℝ)-1)
  have fin : ∑' n, f n ≠ ⊤ := (sum.trans ENNReal.ofReal_lt_top).ne
  have fe {n : ℕ} (hn : n ∈ N) : f n = ediam (t n)^((d : ℝ)-1) := ciSup_pos hn
  have s₁ : ∑ n ∈ fs.toFinset, (f n).toReal ≤ ε/2 := by
    rw [← ENNReal.toReal_sum fun n _ => ne_top_of_tsum_ne_top fin n]
    refine ENNReal.toReal_le_of_le_ofReal (half_pos ε0).le ?_
    exact (sum_le_tsum _).trans sum.le
  have s₂ : ∑ n ∈ fs.toFinset, ε/2*(1/2 : ℝ)^(n+1) ≤ ε/2 := by
    rw [← Finset.mul_sum]
    refine mul_le_of_le_one_right (half_pos ε0).le ?_
    have g := summable_geometric_two
    have : Summable fun n : ℕ => (1/2 : ℝ)^(n+1) := by
      simpa only [pow_succ] using g.mul_right (1/2)
    refine (this.sum_le_tsum _ fun n _ => by positivity).trans_eq ?_
    simp only [pow_succ]
    rw [tsum_mul_right, tsum_geometric_two]; norm_num
  calc _ ≤ ∑ n ∈ fs.toFinset, ((f n).toReal+ε/2*(1/2)^(n+1)) := Finset.sum_le_sum fun n hn => by
        rw [fe (sN (fs.mem_toFinset.mp hn))]; exact rs n
    _ ≤ ε := by rw [Finset.sum_add_distrib]; linarith

section Product
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [FiniteDimensional ℂ F] [ν.IsAddHaarMeasure]

variable {μ ν} in
/-- The union of the two cylinders over thin sets is thin. -/
theorem Thin.prod {S K : Set E} {T L : Set F} (hS : Thin μ S K) (hT : Thin ν T L) (cK : IsCompact K)
    (cL : IsCompact L) : Thin (μ.prod ν) {p | p.1 ∈ S ∨ p.2 ∈ T} (K ×ˢ L) := fun ε ε0 => by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : ProperSpace F := FiniteDimensional.proper ℂ F
  let a := μ.real K
  let b := ν.real L
  have a0 : 0 ≤ a := measureReal_nonneg
  have b0 : 0 ≤ b := measureReal_nonneg
  obtain ⟨χ, sχ, h01, off, i₁, i₂⟩ := hS (ε/(2*(b+1))) (by positivity)
  obtain ⟨ψ, sψ, k01, off', j₁, j₂⟩ := hT (ε/(2*(a+1))) (by positivity)
  have cχ := sχ.continuous
  have cψ := sψ.continuous
  have cχ' : Continuous (fderiv ℝ χ) := sχ.continuous_fderiv (by simp)
  have cψ' : Continuous (fderiv ℝ ψ) := sψ.continuous_fderiv (by simp)
  let φ : E × F → ℝ := fun p => χ p.1*ψ p.2
  have sφ : ContDiff ℝ ∞ φ := (sχ.comp contDiff_fst).mul (sψ.comp contDiff_snd)
  have cφ := sφ.continuous
  have cφ' : Continuous (fderiv ℝ φ) := sφ.continuous_fderiv (by simp)
  have cKL : IsCompact (K ×ˢ L) := cK.prod cL
  -- a sum of functions of one variable
  have sep {f : E → ℝ} {g : F → ℝ} (cf : Continuous f) (cg : Continuous g)
      (hf : ∫ x in K, f x ∂μ ≤ ε/(2*(b+1))) (hg : ∫ y in L, g y ∂ν ≤ ε/(2*(a+1))) :
      ∫ p in K ×ˢ L, (f p.1+g p.2) ∂(μ.prod ν) ≤ ε := by
    have e₁ : ∫ p in K ×ˢ L, f p.1 ∂(μ.prod ν) = (∫ x in K, f x ∂μ)*b := by
      have := setIntegral_prod_mul (μ := μ) (ν := ν) f (fun _ => (1 : ℝ)) K L
      simpa [b] using this
    have e₂ : ∫ p in K ×ˢ L, g p.2 ∂(μ.prod ν) = a*∫ y in L, g y ∂ν := by
      have := setIntegral_prod_mul (μ := μ) (ν := ν) (fun _ => (1 : ℝ)) g K L
      simpa [a] using this
    rw [integral_add (ContinuousOn.integrableOn_compact cKL (by fun_prop))
      (ContinuousOn.integrableOn_compact cKL (by fun_prop)), e₁, e₂]
    have h₁ : ε/(2*(b+1))*b ≤ ε/2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    have h₂ : a*(ε/(2*(a+1))) ≤ ε/2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    linarith [mul_le_mul_of_nonneg_right hf b0, mul_le_mul_of_nonneg_left hg a0]
  refine ⟨φ, sφ, fun p => ⟨mul_nonneg (h01 _).1 (k01 _).1, (mul_le_of_le_one_left (k01 _).1 (h01 _).2).trans (k01 _).2⟩, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨h | h, hx, hy⟩
    · filter_upwards [continuous_fst.continuousAt.eventually (off x ⟨h, hx⟩)] with p hp
      simp only [φ, hp, zero_mul]
    · filter_upwards [continuous_snd.continuousAt.eventually (off' y ⟨h, hy⟩)] with p hp
      simp only [φ, hp, mul_zero]
  · refine le_trans (setIntegral_mono (ContinuousOn.integrableOn_compact cKL (by fun_prop))
      (ContinuousOn.integrableOn_compact cKL (by fun_prop)) fun p => ?_)
      (sep (f := fun x => 1-χ x) (g := fun y => 1-ψ y) (by fun_prop) (by fun_prop) i₁ j₁)
    simp only [φ]
    nlinarith [(h01 p.1).2, (k01 p.2).2, (h01 p.1).1, (k01 p.2).1]
  · refine le_trans (setIntegral_mono (ContinuousOn.integrableOn_compact cKL (by fun_prop))
      (ContinuousOn.integrableOn_compact cKL (by fun_prop)) fun p => ?_)
      (sep (f := fun x => ‖fderiv ℝ χ x‖) (g := fun y => ‖fderiv ℝ ψ y‖) (by fun_prop) (by fun_prop) i₂ j₂)
    have d₁ : HasFDerivAt (fun q : E × F => χ q.1) ((fderiv ℝ χ p.1).comp (ContinuousLinearMap.fst ℝ E F)) p :=
      ((sχ.differentiable (by simp)) p.1).hasFDerivAt.comp p hasFDerivAt_fst
    have d₂ : HasFDerivAt (fun q : E × F => ψ q.2) ((fderiv ℝ ψ p.2).comp (ContinuousLinearMap.snd ℝ E F)) p :=
      ((sψ.differentiable (by simp)) p.2).hasFDerivAt.comp p hasFDerivAt_snd
    change ‖fderiv ℝ φ p‖ ≤ _
    rw [show fderiv ℝ φ p = _ from (d₁.mul d₂).fderiv]
    have n₁ : ‖(fderiv ℝ χ p.1).comp (ContinuousLinearMap.fst ℝ E F)‖ ≤ ‖fderiv ℝ χ p.1‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ E F))
    have n₂ : ‖(fderiv ℝ ψ p.2).comp (ContinuousLinearMap.snd ℝ E F)‖ ≤ ‖fderiv ℝ ψ p.2‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ E F))
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (h01 _).1, Real.norm_of_nonneg (k01 _).1]
    have m₁ := mul_le_mul_of_nonneg_right (h01 p.1).2 (norm_nonneg
      ((fderiv ℝ ψ p.2).comp (ContinuousLinearMap.snd ℝ E F)))
    have m₂ := mul_le_mul_of_nonneg_right (k01 p.2).2 (norm_nonneg
      ((fderiv ℝ χ p.1).comp (ContinuousLinearMap.fst ℝ E F)))
    linarith
end Product
end HarmonicMaps
