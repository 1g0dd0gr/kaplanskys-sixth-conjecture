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

public import LeanK6.SphereIntegrality.HarmonicMaps.Dirichlet

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The size of the kernel and the energy of the initial map -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.Net
open scoped RealInnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {A : ClosedHermitianForm Γ X} (s : A.Scale) [MeasurableSpace A.E] [BorelSpace A.E]

theorem Bm_high (i : s.net.ι) : ∃ B, 0 < B ∧ ∀ z ∈ closedBall (0 : A.E) 3, ‖Bm s (s.centre i) z‖ ≤ B := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : A.E) 3).exists_bound_of_continuousOn ((Bm_smooth s (s.centre i)).continuousOn.mono three_sub)
  exact ⟨|M|+1, by positivity, fun z hz => (hM z hz).trans (by linarith [le_abs_self M])⟩

/-- The kernel is bounded below near the diagonal. -/
theorem heat_low (i : s.net.ι) : ∃ c a : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < a ∧ ∀ h, 0 < h → ∀ z ∈ closedBall (0 : A.E) 2, ∀ z' ∈ closedBall (0 : A.E) 2, ‖z'-z‖ ≤ c*h →
    a ≤ (heat s h).F i z z'*((cur s).D i z*(cur s).D i z') := by
  obtain ⟨B, B0, hB⟩ := Bm_high s i
  have sub : closedBall (0 : A.E) 2 ⊆ ball 0 4 := closedBall_subset_ball (by norm_num)
  have c₁ : ContinuousOn (fun z => amp s.net i z*(cur s).D i z) (closedBall (0 : A.E) 2) :=
    (amp_smooth s.net i).continuous.continuousOn.mul (((cur s).sD i).continuousOn.mono sub)
  obtain ⟨z₀, h₀, m⟩ := (isCompact_closedBall (0 : A.E) 2).exists_isMinOn ⟨0, mem_closedBall_self (by norm_num)⟩ c₁
  have p (z : A.E) (hz : z ∈ closedBall (0 : A.E) 2) : 0 < amp s.net i z*(cur s).D i z := mul_pos (amp_pos _ i hz) ((cur s).pos i z (sub hz))
  set a := amp s.net i z₀*(cur s).D i z₀
  have a0 : 0 < a := p z₀ h₀
  refine ⟨min 1 B⁻¹, a*a, lt_min one_pos (by positivity), min_le_left _ _, by positivity, fun h h0 z hz z' hz' d => ?_⟩
  have m₁ : a ≤ _ := m hz
  have m₂ : a ≤ _ := m hz'
  have e : (heat s h).F i z z' = amp s.net i z*amp s.net i z' := by
    change pairK _ _ _ _ _ = _
    rw [pairK, bell_one, mul_one]
    set v := h⁻¹ • (z'-z)
    have nv : ‖v‖ ≤ min 1 B⁻¹ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0]; linarith
    have T : ‖(1/2 : ℝ) • (Bm s (s.centre i) z+Bm s (s.centre i) z') v‖ ≤ B*‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have b₁ := hB z (closedBall_subset_closedBall (by norm_num) hz)
      have b₂ := hB z' (closedBall_subset_closedBall (by norm_num) hz')
      have := (Bm s (s.centre i) z+Bm s (s.centre i) z').le_of_opNorm_le ((norm_add_le _ _).trans (add_le_add b₁ b₂)) v
      linarith
    refine (real_inner_le_norm _ _).trans ?_
    have n1 := nv.trans (min_le_left _ _)
    have n2 := nv.trans (min_le_right _ _)
    have n3 : B*‖v‖ ≤ 1 := by rwa [← le_div_iff₀' B0, one_div]
    nlinarith [norm_nonneg v, norm_nonneg ((1/2 : ℝ) • (Bm s (s.centre i) z+Bm s (s.centre i) z') v)]
  rw [e]
  calc a*a ≤ (amp s.net i z*(cur s).D i z)*(amp s.net i z'*(cur s).D i z') := mul_le_mul m₁ m₂ a0.le (p z hz).le
    _ = _ := by ring

/-- The kernel is bounded and vanishes away from the diagonal. -/
theorem heat_high (i : s.net.ι) : ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ h, 0 < h → ∀ z z', (heat s h).F i z z'*(cur s).D i z' ≤ C ∧
    (R*h < ‖z'-z‖ → (heat s h).F i z z' = 0) := by
  obtain ⟨c, c0, hc⟩ := Bm_low s i
  have cD : ContinuousOn (fun z => amp s.net i z*(cur s).D i z) (closedBall (0 : A.E) 3) :=
    (amp_smooth s.net i).continuous.continuousOn.mul (((cur s).sD i).continuousOn.mono three_sub)
  obtain ⟨M₁, h₁⟩ := (isCompact_closedBall (0 : A.E) 3).exists_bound_of_continuousOn cD
  obtain ⟨M₂, h₂⟩ := (isCompact_closedBall (0 : A.E) 3).exists_bound_of_continuousOn (amp_smooth s.net i).continuous.continuousOn
  have R0 : 0 < 800/c+1 := by positivity
  refine ⟨800/c+1, |M₂| * |M₁|, R0, by positivity, fun h h0 z z' => ?_⟩
  by_cases hz : z ∈ closedBall (0 : A.E) 3
  swap
  · rw [(heat s h).off i z z' hz, zero_mul]; exact ⟨by positivity, fun _ => rfl⟩
  by_cases hz' : z' ∈ closedBall (0 : A.E) 3
  swap
  · rw [(heat s h).off' i z z' hz', zero_mul]; exact ⟨by positivity, fun _ => rfl⟩
  change pairK _ _ _ _ _*_ ≤ _ ∧ (_ → pairK _ _ _ _ _ = 0)
  rw [pairK]
  refine ⟨?_, fun far => ?_⟩
  · set t := bell _
    have a₁ : amp s.net i z ≤ |M₂| := ((le_abs_self _).trans (h₂ z hz)).trans (le_abs_self _)
    have a₂ : amp s.net i z'*(cur s).D i z' ≤ |M₁| := ((le_abs_self _).trans (h₁ z' hz')).trans (le_abs_self _)
    have p : 0 ≤ amp s.net i z'*(cur s).D i z' := mul_nonneg (amp_nonneg _ i _) ((cur s).pos i z' (three_sub hz')).le
    have t1 : t ≤ 1 := bell_le _
    have t0 : 0 ≤ t := bell_nonneg _
    calc amp s.net i z*amp s.net i z'*t*(cur s).D i z' = amp s.net i z*(amp s.net i z'*(cur s).D i z')*t := by ring
      _ ≤ |M₂| * |M₁| * 1 := by
          refine mul_le_mul (mul_le_mul a₁ a₂ p (abs_nonneg _)) t1 t0 (by positivity)
      _ = _ := mul_one _
  · rw [bell_zero, mul_zero]
    set v := h⁻¹ • (z'-z)
    have nv : 800/c+1 ≤ ‖v‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_eq_div, le_div_iff₀ h0]; exact far.le
    have e : ⟪(1/2 : ℝ) • (Bm s (s.centre i) z+Bm s (s.centre i) z') v, v⟫ = 1/2*(⟪Bm s (s.centre i) z v, v⟫+⟪Bm s (s.centre i) z' v, v⟫) := by
      rw [real_inner_smul_left, ← inner_add_left]; rfl
    rw [e]
    have b₁ := hc z hz v
    have b₂ := hc z' hz' v
    have q : 800 ≤ c*‖v‖ := by
      have := mul_le_mul_of_nonneg_left nv c0.le
      rw [mul_add, mul_div_cancel₀ _ c0.ne'] at this
      linarith
    have w : 1 ≤ ‖v‖ := le_trans (by linarith [show 0 < 800/c by positivity]) nv
    nlinarith

/-- The energy of a Lipschitz map. -/
theorem energy_le {Y : Type} [MetricSpace Y] [MulAction Γ Y] [IsIsometricSMul Γ Y] {u₀ : X → Y} (hu : Cts s.net u₀)
    (e₀ : ∀ (g : Γ) x, u₀ (g • x) = g • u₀ x) {Λ : ℝ}
    (lip : ∀ i, ∀ z ∈ closedBall (0 : A.E) 3, ∀ z' ∈ closedBall (0 : A.E) 3, dist (u₀ (s.net.c i z)) (u₀ (s.net.c i z')) ≤ Λ*‖z-z'‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h, 0 < h → (heat s h).J (cur s) (fun x y => dist (u₀ x) (u₀ y)^2) ≤ C*h^(finrank ℝ A.E+2) := by
  choose R C R0 C0 H using heat_high s
  let v := volume.real (ball (0 : A.E) 1)
  let k (i : s.net.ι) : ℝ := C i*(Λ*R i)^2*(R i^finrank ℝ A.E*v)
  have k0 (i : s.net.ι) : 0 ≤ k i := by have := C0 i; have := (R0 i).le; positivity
  let V := ∑ i, ∫ z in closedBall (0 : A.E) 3, (cur s).D i z
  refine ⟨(∑ i, k i)*|V|, mul_nonneg (Finset.sum_nonneg fun i _ => k0 i) (abs_nonneg _), fun h h0 => ?_⟩
  have := (heat s h).J_le (cur s) (inv_dist hu hu e₀ e₀) (a := (∑ i, k i)*h^(finrank ℝ A.E+2)) (V := V) (fun i z hz => ?_) rfl
  · refine this.trans ?_
    have : 0 ≤ ∑ i, k i := Finset.sum_nonneg fun i _ => k0 i
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self V) (mul_nonneg this (pow_nonneg h0.le (finrank ℝ A.E+2)))]
  · have le : k i ≤ ∑ i, k i := Finset.single_le_sum (fun i _ => k0 i) (Finset.mem_univ i)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right le (by positivity))
    have Ri := R0 i
    have Ci := C0 i
    have off : ∀ z' ∉ closedBall z (R i*h), (heat s h).F i z z'*(dist (u₀ (s.net.c i z)) (u₀ (s.net.c i z'))^2*(cur s).D i z') = 0 := fun z' hz' => by
      rw [mem_closedBall, not_le, dist_eq_norm] at hz'
      rw [(H i h h0 z z').2 hz', zero_mul]
    rw [Ker.seg, ← setIntegral_eq_integral_of_forall_compl_eq_zero off]
    have b := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := closedBall z (R i*h)) (C := C i*(Λ*(R i*h))^2)
      (f := fun z' => (heat s h).F i z z'*(dist (u₀ (s.net.c i z)) (u₀ (s.net.c i z'))^2*(cur s).D i z')) measure_closedBall_lt_top fun z' hz' => ?_
    · refine (le_abs_self _).trans (b.trans_eq ?_)
      rw [Measure.addHaar_real_closedBall _ _ (by positivity)]
      simp only [k, v]
      ring
    · by_cases h3 : z' ∈ closedBall (0 : A.E) 3
      · have p₁ := (heat s h).nonneg i z z'
        have p₂ := ((cur s).pos i z' (three_sub h3)).le
        rw [Real.norm_of_nonneg (by positivity)]
        have d : dist (u₀ (s.net.c i z)) (u₀ (s.net.c i z')) ≤ |Λ| * (R i*h) := by
          refine (lip i z hz z' h3).trans ?_
          rw [mem_closedBall, dist_comm, dist_eq_norm] at hz'
          exact (mul_le_mul_of_nonneg_right (le_abs_self Λ) (norm_nonneg _)).trans (by gcongr)
        have d2 : dist (u₀ (s.net.c i z)) (u₀ (s.net.c i z'))^2 ≤ (Λ*(R i*h))^2 := by
          refine (pow_le_pow_left₀ dist_nonneg d 2).trans_eq ?_
          rw [mul_pow, sq_abs, ← mul_pow]
        calc _ = ((heat s h).F i z z'*(cur s).D i z')*dist (u₀ (s.net.c i z)) (u₀ (s.net.c i z'))^2 := by ring
          _ ≤ _ := mul_le_mul (H i h h0 z z').1 d2 (sq_nonneg _) Ci
      · rw [(heat s h).off' i z z' h3, zero_mul, norm_zero]
        positivity
end HarmonicMaps
