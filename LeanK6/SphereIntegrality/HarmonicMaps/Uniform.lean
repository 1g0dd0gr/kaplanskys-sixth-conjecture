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

public import LeanK6.SphereIntegrality.HarmonicMaps.Reach
public import LeanK6.SphereIntegrality.HarmonicMaps.Trail
public import LeanK6.SphereIntegrality.HarmonicMaps.Chain

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The uniform bound of the oscillation -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open HMap (retr retr_in retr_norm retr_lip)
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.Net

attribute [local instance] InnerProductSpace.complexToReal

/-- Two values which are far on balls give a lower bound of the double integral. -/
theorem double_low {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace Y] {f : E → Y} {c m : ℝ} (c0 : 0 < c) (c1 : c ≤ 1) (m0 : 0 ≤ m) {z₀ z₁ : E} (h₀ : z₀ ∈ closedBall (0 : E) 2) (h₁ : z₁ ∈ closedBall (0 : E) 2)
    (h : ∀ z ∈ ball z₀ c, ∀ z' ∈ ball z₁ c, m ≤ dist (f z) (f z')) :
    ENNReal.ofReal (m^2*(volume.real (ball (0 : E) (c/4)))^2) ≤ ∫⁻ z in closedBall (0 : E) 2, ∫⁻ z' in closedBall (0 : E) 2, ENNReal.ofReal (dist (f z) (f z')^2) := by
  have sub {z₀ : E} (h₀ : z₀ ∈ closedBall (0 : E) 2) : ball ((1-c/4) • z₀) (c/4) ⊆ ball z₀ c ∩ closedBall 0 2 := by
    intro z hz
    rw [mem_closedBall_zero_iff] at h₀
    rw [mem_ball_iff_norm] at hz
    constructor
    · rw [mem_ball_iff_norm]
      have : z-z₀ = (z-(1-c/4) • z₀)-(c/4) • z₀ := by module
      rw [this]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith
    · rw [mem_closedBall_zero_iff]
      have : z = (z-(1-c/4) • z₀)+(1-c/4) • z₀ := by module
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith
  have v (z : E) : volume (ball z (c/4)) = ENNReal.ofReal (volume.real (ball (0 : E) (c/4))) := by
    rw [Measure.addHaar_ball_center, measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  set V := volume.real (ball (0 : E) (c/4))
  have V0 : 0 ≤ V := measureReal_nonneg
  calc ENNReal.ofReal (m^2*V^2) = ∫⁻ _ in ball ((1-c/4) • z₀) (c/4), ∫⁻ _ in ball ((1-c/4) • z₁) (c/4), ENNReal.ofReal (m^2) := by
        rw [setLIntegral_const, setLIntegral_const, v, v, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ∫⁻ z in ball ((1-c/4) • z₀) (c/4), ∫⁻ z' in ball ((1-c/4) • z₁) (c/4), ENNReal.ofReal (dist (f z) (f z')^2) := by
        refine setLIntegral_mono' measurableSet_ball fun z hz => setLIntegral_mono' measurableSet_ball fun z' hz' => ?_
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ m0 (h z (sub h₀ hz).1 z' (sub h₁ hz').1) 2)
    _ ≤ ∫⁻ z in ball ((1-c/4) • z₀) (c/4), ∫⁻ z' in closedBall (0 : E) 2, ENNReal.ofReal (dist (f z) (f z')^2) :=
        lintegral_mono fun z => lintegral_mono_set ((sub h₁).trans inter_subset_right)
    _ ≤ _ := lintegral_mono_set ((sub h₀).trans inter_subset_right)

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {A : ClosedHermitianForm Γ X} (s : A.Scale)

/-- The oscillation is attained. -/
theorem osc_attained {Y : Type} [PseudoMetricSpace Y] {U : X → Y} (hU : Cts s.net U) (M₀ : ℝ) : ∃ M, Osc s U M ∧ (M ≤ M₀ ∨ ∃ i,
    ∃ z ∈ closedBall (0 : A.E) 2, ∃ z' ∈ closedBall (0 : A.E) 2, dist (U (s.net.c i z)) (U (s.net.c i z')) = M) := by
  have sub : closedBall (0 : A.E) 2 ⊆ ball 0 4 := closedBall_subset_ball (by norm_num)
  have e (i : s.net.ι) : ∃ p ∈ closedBall (0 : A.E) 2 ×ˢ closedBall (0 : A.E) 2, IsMaxOn (fun p : A.E × A.E => dist (U (s.net.c i p.1)) (U (s.net.c i p.2)))
      (closedBall (0 : A.E) 2 ×ˢ closedBall (0 : A.E) 2) p := by
    refine ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).exists_isMaxOn ⟨(0, 0), by simp⟩ ?_
    have c := hU i 1
    simp only [one_smul] at c
    exact continuous_dist.comp_continuousOn ((c.comp continuousOn_fst fun p hp => sub (mem_prod.mp hp).1).prodMk
      (c.comp continuousOn_snd fun p hp => sub (mem_prod.mp hp).2))
  choose p hp m using e
  by_cases ne : Nonempty s.net.ι
  · obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => dist (U (s.net.c i (p i).1)) (U (s.net.c i (p i).2))) Finset.univ_nonempty
    exact ⟨_, fun j z hz z' hz' => (m j (show (z, z') ∈ _ from ⟨hz, hz'⟩)).trans (hi j (Finset.mem_univ j)), Or.inr ⟨i, _, (hp i).1, _, (hp i).2, rfl⟩⟩
  · exact ⟨M₀, fun i => (ne ⟨i⟩).elim, Or.inl le_rfl⟩

variable [MeasurableSpace A.E] [BorelSpace A.E]

/-- The double integral in a chart of the net is bounded by the energy. -/
theorem double_high (i : s.net.ι) : ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ ∀ h, 0 < h → h < h₁ → ∀ {Y : Type} [MetricSpace Y] [MulAction Γ Y] [IsIsometricSMul Γ Y]
    (U : X → Y), Cts s.net U → (∀ (g : Γ) x, U (g • x) = g • U x) → ∀ B : ℝ, 0 ≤ B →
      (heat s h).J (cur s) (fun x y => dist (U x) (U y)^2) ≤ B*h^(finrank ℝ A.E+2) →
        ∫⁻ z in closedBall (0 : A.E) 2, ∫⁻ z' in closedBall (0 : A.E) 2, ENNReal.ofReal (dist (U (s.net.c i (retr 2 z))) (U (s.net.c i (retr 2 z')))^2) ≤
          ENNReal.ofReal (C*B) := by
  obtain ⟨c, a, c0, c1, a0, low⟩ := heat_low s i
  refine ⟨(5/c)^(finrank ℝ A.E+2)*a⁻¹, 1, by positivity, one_pos, fun h h0 hh Y _ _ _ U hU eU B B0 hB => ?_⟩
  have sub : closedBall (0 : A.E) 2 ⊆ ball 0 4 := closedBall_subset_ball (by norm_num)
  have ch : c*h ≤ 1 := by nlinarith
  have ch0 : 0 < c*h := by positivity
  set N := ⌈4/(c*h)⌉₊ with hN
  have N4 : 4/(c*h) ≤ N := Nat.le_ceil _
  have N5 : (N : ℝ) ≤ 5/(c*h) := by
    have : (N : ℝ) < 4/(c*h)+1 := Nat.ceil_lt_add_one (by positivity)
    have q : 1 ≤ 1/(c*h) := by rw [le_div_iff₀ ch0, one_mul]; exact ch
    have : 5/(c*h) = 4/(c*h)+1/(c*h) := by ring
    linarith
  have N0 : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  have Nd : 4/(N : ℝ) ≤ c*h := by rw [div_le_iff₀ N0', ← div_le_iff₀' ch0]; exact N4
  let f (z : A.E) : Y := U (s.net.c i (retr 2 z))
  have cr : Continuous (retr (E := A.E) 2) := (LipschitzWith.of_dist_le_mul (K := 2) fun x y => by
    rw [dist_eq_norm, dist_eq_norm]; exact retr_lip two_pos x y).continuous
  have cU := hU i 1
  simp only [one_smul] at cU
  have cf : Continuous f := cU.comp_continuous cr fun z => sub (mem_closedBall_zero_iff.mpr (retr_norm two_pos z))
  have ef {z : A.E} (hz : z ∈ closedBall (0 : A.E) 2) : f z = U (s.net.c i z) := by
    simp only [f]; rw [retr_in two_pos (mem_closedBall_zero_iff.mp hz)]
  have k := chain cf (convex_closedBall (0 : A.E) 2) measurableSet_closedBall (D := 4) (fun z hz z' hz' => by
    rw [mem_closedBall_zero_iff] at hz hz'
    linarith [norm_sub_le z' z]) N0
  refine k.trans ?_
  let S : Set (A.E × A.E) := (closedBall 0 2 ×ˢ closedBall 0 2) ∩ {p | ‖p.2-p.1‖ ≤ 4/N}
  have mS : MeasurableSet S := (measurableSet_closedBall.prod measurableSet_closedBall).inter (isClosed_le (by fun_prop) continuous_const).measurableSet
  have cd : Continuous fun p : A.E × A.E => dist (f p.1) (f p.2)^2 := by fun_prop
  have iS : IntegrableOn (fun p : A.E × A.E => dist (f p.1) (f p.2)^2) S (volume.prod volume) :=
    (cd.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).mono_set inter_subset_left
  have J := (heat s h).J_ge (cur s) (inv_dist hU hU eU eU) (fun x y => sq_nonneg _) i mS
    (inter_subset_left.trans (prod_mono (closedBall_subset_closedBall (by norm_num)) (closedBall_subset_closedBall (by norm_num)))) a0.le
    fun p hp => low h h0 _ hp.1.1 _ hp.1.2 ((mem_ofPred_eq ▸ hp.2).trans Nd)
  have e₁ : ∫ p in S, a*dist (U (s.net.c i p.1)) (U (s.net.c i p.2))^2 ∂(volume.prod volume) = a*∫ p in S, dist (f p.1) (f p.2)^2 ∂(volume.prod volume) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun mS fun p hp => by simp only [ef hp.1.1, ef hp.1.2]
  rw [e₁] at J
  have J' : ∫ p in S, dist (f p.1) (f p.2)^2 ∂(volume.prod volume) ≤ a⁻¹*(B*h^(finrank ℝ A.E+2)) := by
    rw [le_inv_mul_iff₀ a0]; exact J.trans hB
  have e₂ : ∫⁻ z in closedBall (0 : A.E) 2, ∫⁻ z' in closedBall (0 : A.E) 2, (if ‖z'-z‖ ≤ 4/N then ENNReal.ofReal (dist (f z) (f z')^2) else 0) =
      ENNReal.ofReal (∫ p in S, dist (f p.1) (f p.2)^2 ∂(volume.prod volume)) := by
    rw [ofReal_integral_eq_lintegral_ofReal iS (.of_forall fun p => sq_nonneg _)]
    have q : MeasurableSet {p : A.E × A.E | ‖p.2-p.1‖ ≤ 4/N} := (isClosed_le (by fun_prop) continuous_const).measurableSet
    have mF : Measurable fun p : A.E × A.E => if ‖p.2-p.1‖ ≤ 4/N then ENNReal.ofReal (dist (f p.1) (f p.2)^2) else 0 :=
      Measurable.ite q cd.measurable.ennreal_ofReal measurable_const
    rw [← lintegral_prod (μ := volume.restrict (closedBall (0 : A.E) 2)) (ν := volume.restrict (closedBall (0 : A.E) 2))
      (fun p : A.E × A.E => if ‖p.2-p.1‖ ≤ 4/N then ENNReal.ofReal (dist (f p.1) (f p.2)^2) else 0) mF.aemeasurable, Measure.prod_restrict,
      show S = {p : A.E × A.E | ‖p.2-p.1‖ ≤ 4/N} ∩ (closedBall 0 2 ×ˢ closedBall 0 2) from inter_comm _ _, ← setLIntegral_indicator q]
    refine lintegral_congr fun p => ?_
    simp only [indicator, mem_ofPred_eq]
  rw [e₂, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (N : ℝ)^(finrank ℝ A.E+2)*_ ≤ (5/(c*h))^(finrank ℝ A.E+2)*(a⁻¹*(B*h^(finrank ℝ A.E+2))) := by
        refine mul_le_mul (pow_le_pow_left₀ N0'.le N5 _) J' (setIntegral_nonneg mS fun _ _ => sq_nonneg _) (by positivity)
    _ = (5/(c*h)*h)^(finrank ℝ A.E+2)*a⁻¹*B := by rw [mul_pow]; ring
    _ = _ := by congr 3; field_simp

/-- The oscillation of the fixed points is bounded, for all small widths. -/
theorem osc_bound {Y : Type} [MetricSpace Y] [Hadamard Y] [ProperSpace Y] [MulAction Γ Y] [IsIsometricSMul Γ Y] {u₀ : X → Y} (hu : Cts s.net u₀)
    (e₀ : ∀ (g : Γ) x, u₀ (g • x) = g • u₀ x) {Λ : ℝ}
    (lip : ∀ i, ∀ z ∈ closedBall (0 : A.E) 3, ∀ z' ∈ closedBall (0 : A.E) 3, dist (u₀ (s.net.c i z)) (u₀ (s.net.c i z')) ≤ Λ*‖z-z'‖) :
    ∃ C h₁ : ℝ, 0 < C ∧ 0 < h₁ ∧ ∀ h, 0 < h → h < h₁ → ∀ U : X → Y, Sol s h (h^3) u₀ U → Osc s U C := by
  obtain ⟨B, B0, hB⟩ := energy_le s hu e₀ lip
  choose C h₁ C0 h₁0 H using double_high s
  choose c h₂ c0 h₂0 H' using fun i => osc_small (s := s) i (η := 1/4) (by norm_num)
  let v (i : s.net.ι) := volume.real (ball (0 : A.E) (min (c i) 1/2/4))
  have v0 (i : s.net.ι) : 0 < v i := by
    have : 0 < min (c i) 1/2/4 := div_pos (div_pos (lt_min (c0 i) one_pos) (by norm_num)) (by norm_num)
    exact ENNReal.toReal_pos (measure_ball_pos _ _ this).ne' measure_ball_lt_top.ne
  -- a common width
  have wd : ∃ h₃, 0 < h₃ ∧ ∀ i, h₃ ≤ h₁ i ∧ h₃ ≤ h₂ i := by
    by_cases ne : Nonempty s.net.ι
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty fun i => min (h₁ i) (h₂ i), (Finset.lt_inf'_iff _).mpr fun i _ => lt_min (h₁0 i) (h₂0 i),
        fun i => ⟨(Finset.inf'_le _ (Finset.mem_univ i)).trans (min_le_left _ _), (Finset.inf'_le _ (Finset.mem_univ i)).trans (min_le_right _ _)⟩⟩
    · exact ⟨1, one_pos, fun i => (ne ⟨i⟩).elim⟩
  obtain ⟨h₃, h₃0, hh₃⟩ := wd
  let M₀ := 4*|Λ|+1
  have M₀0 : 0 < M₀ := by positivity
  let k (i : s.net.ι) : ℝ := 4*(C i*B)/(v i)^2
  have k0 (i : s.net.ι) : 0 ≤ k i := by have := C0 i; positivity
  let T := M₀+(∑ i, k i+1)
  have sum0 : 0 ≤ ∑ i, k i := Finset.sum_nonneg fun i _ => k0 i
  refine ⟨T, min h₃ 1, by positivity, lt_min h₃0 one_pos, fun h h0 hh U hS => ?_⟩
  have hh3 := hh.trans_le (min_le_left _ _)
  have hh1 := hh.trans_le (min_le_right _ _)
  have cU := hS.next.2.1
  obtain ⟨M, oM, alt⟩ := osc_attained s cU M₀
  refine oM.mono ?_
  rcases alt with le | ⟨i, z, hz, z', hz', e⟩
  · linarith
  by_cases le : M ≤ M₀
  · linarith
  rw [not_le] at le
  have M0 : 0 < M := M₀0.trans le
  have ou : Osc s u₀ M := fun j z hz z' hz' => by
    refine (lip j z (closedBall_subset_closedBall (by norm_num) hz) z' (closedBall_subset_closedBall (by norm_num) hz')).trans ?_
    rw [mem_closedBall_zero_iff] at hz hz'
    have := norm_sub_le z z'
    nlinarith [le_abs_self Λ, abs_nonneg Λ, norm_nonneg (z-z')]
  have small := H' i h h0 (hh3.trans_le (hh₃ i).2) Y u₀ U e₀ hS.equi hS.next M M0 oM ou
  have E := hS.energy hu e₀ (pow_lt_one₀ h0.le hh1 (by norm_num))
  have up := H i h h0 (hh3.trans_le (hh₃ i).1) U cU hS.equi B B0 (E.trans (hB h h0))
  -- the lower bound, with the retraction
  have rt {z₀ x : A.E} (h₀ : z₀ ∈ closedBall (0 : A.E) 2) : dist (retr 2 x) z₀ ≤ 2*dist x z₀ := by
    have := retr_lip two_pos x z₀
    rwa [retr_in two_pos (mem_closedBall_zero_iff.mp h₀), ← dist_eq_norm, ← dist_eq_norm] at this
  let f (x : A.E) : Y := U (s.net.c i (retr 2 x))
  have mc : min (c i) 1/2 ≤ c i/2 := by linarith [min_le_left (c i) 1]
  have near {z₀ x : A.E} (h₀ : z₀ ∈ closedBall (0 : A.E) 2) (hx : x ∈ ball z₀ (min (c i) 1/2)) : dist (U (s.net.c i z₀)) (f x) ≤ 1/4*M := by
    refine small z₀ h₀ _ ((rt h₀).trans_lt ?_)
    rw [mem_ball] at hx
    linarith
  have lo := double_low (f := f) (c := min (c i) 1/2) (m := M/2) (div_pos (lt_min (c0 i) one_pos) (by norm_num)) (by linarith [min_le_right (c i) 1])
    (by positivity) hz hz' fun x hx x' hx' => by
      have a₁ := near hz hx
      have a₂ := near hz' hx'
      rw [dist_comm] at a₂
      have := dist_triangle4 (U (s.net.c i z)) (f x) (f x') (U (s.net.c i z'))
      rw [e] at this
      linarith
  have fin := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (C0 i) B0)).mp (lo.trans up)
  have hk : M^2 ≤ k i := by
    rw [le_div_iff₀ (pow_pos (v0 i) 2)]
    have : (M/2)^2*(v i)^2 = M^2*(v i)^2/4 := by ring
    have f' : (M/2)^2*(v i)^2 ≤ C i*B := fin
    linarith
  have hk' : k i ≤ ∑ i, k i := Finset.single_le_sum (fun i _ => k0 i) (Finset.mem_univ i)
  have : M ≤ k i+1 := by nlinarith [sq_nonneg (M-1)]
  linarith
end HarmonicMaps
