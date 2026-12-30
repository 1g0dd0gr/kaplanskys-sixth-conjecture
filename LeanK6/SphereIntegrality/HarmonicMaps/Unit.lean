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

public import LeanK6.SphereIntegrality.HarmonicMaps.Balance
public import LeanK6.SphereIntegrality.HarmonicMaps.Germ
public import LeanK6.Rigidity.HarmonicForms.Stokes

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The kernel of small width on a Kähler manifold -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.Net
open scoped ContDiff RealInnerProductSpace

section Net
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  (N : Net Γ X W)

theorem bump_sq : Bump (fun x : W => bump₂ W x^2) :=
  ⟨(bump₂ W).contDiff.pow 2, fun x hx => by simp only [bump₂_off hx, zero_pow two_ne_zero]⟩

/-- The sum of the squares of the translates of the bump functions. -/
def sqt (p : X) : ℝ := ∑ i, N.av (1 : Γ →* (ℝ →L[ℝ] ℝ)) i (fun x => bump₂ W x^2) p

theorem sqt_mem : sqt N ∈ N.sect (1 : Γ →* (ℝ →L[ℝ] ℝ)) := by
  have := (N.sect (1 : Γ →* (ℝ →L[ℝ] ℝ))).sum_mem fun i (_ : i ∈ Finset.univ) => av_mem (N := N) (i := i) (ρ := 1) bump_sq
  convert this using 1
  funext p
  rw [sqt, Finset.sum_apply]

theorem sqt_inv (g : Γ) (p : X) : sqt N (g • p) = sqt N p := (sqt_mem N).2 g p

theorem one_le_sqt (p : X) : 1 ≤ sqt N p := by
  obtain ⟨g, i, x, hx, rfl⟩ := N.cover p
  rw [sqt_inv]
  have hx' : x ∈ ball (0 : W) 4 := ball_subset_ball (by norm_num) hx
  have term : ∀ (j : N.ι) (g : Γ), 0 ≤ N.ext j (fun x => bump₂ W x^2) (g⁻¹ • N.c i x) := fun j g => N.ext_nonneg (fun _ => sq_nonneg _) _
  have av0 : ∀ j, 0 ≤ N.av (1 : Γ →* (ℝ →L[ℝ] ℝ)) j (fun x => bump₂ W x^2) (N.c i x) := fun j => finsum_nonneg fun g => term j g
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => av0 j) (Finset.mem_univ i))
  have s := single_le_finsum (1 : Γ) (N.av_support (ρ := (1 : Γ →* (ℝ →L[ℝ] ℝ))) i (fun x => bump₂ W x^2) (N.c i x)) fun g => term i g
  refine le_trans ?_ s
  change 1 ≤ N.ext i (fun x => bump₂ W x^2) ((1 : Γ)⁻¹ • N.c i x)
  rw [inv_one, one_smul, ext_at i _ hx']
  refine le_trans ?_ ((N.chart i).total_le (fun z => sq_nonneg (bump₂ W z)) x)
  rw [(bump₂ W).one_of_mem_closedBall, one_pow]
  exact closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2) (ball_subset_closedBall hx)

/-- The square roots of the weights of a partition of unity. -/
def amp (i : N.ι) (x : W) : ℝ := bump₂ W x*(√(sqt N (N.c i x)))⁻¹

theorem amp_nonneg (i : N.ι) (x : W) : 0 ≤ amp N i x := mul_nonneg (bump₂ W).nonneg (by positivity)

theorem amp_off (i : N.ι) {x : W} (hx : x ∉ closedBall (0 : W) 3) : amp N i x = 0 := by rw [amp, bump₂_off hx, zero_mul]

theorem amp_pos (i : N.ι) {x : W} (hx : x ∈ closedBall (0 : W) 2) : 0 < amp N i x := by
  rw [amp, (bump₂ W).one_of_mem_closedBall hx, one_mul]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (one_pos.trans_le (one_le_sqt N _)))

theorem amp_smooth (i : N.ι) : ContDiff ℝ ∞ (amp N i) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ closedBall (0 : W) 3
  · have h₁ : ContDiffAt ℝ ∞ (fun x => sqt N (N.c i x)) x := ((sqt_mem N).1 i).contDiffAt (isOpen_ball.mem_nhds (three_sub hx))
    have p := one_pos.trans_le (one_le_sqt N (N.c i x))
    exact (bump₂ W).contDiff.contDiffAt.mul ((h₁.sqrt p.ne').inv (Real.sqrt_pos.mpr p).ne')
  · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy using amp_off N i hy

theorem amp_sum (p : X) : ∑ i, ∑ᶠ g : Γ, N.ext i (fun x => amp N i x^2) (g⁻¹ • p) = 1 := by
  have T0 : sqt N p ≠ 0 := (one_pos.trans_le (one_le_sqt N p)).ne'
  have e (i : N.ι) (g : Γ) : N.ext i (fun x => amp N i x^2) (g⁻¹ • p) = (sqt N p)⁻¹*N.ext i (fun x => bump₂ W x^2) (g⁻¹ • p) := by
    by_cases ex : ∃ x ∈ ball (0 : W) 4, N.c i x = g⁻¹ • p
    · obtain ⟨x, hx, ex⟩ := ex
      have t : sqt N (N.c i x) = sqt N p := by rw [ex, sqt_inv]
      rw [← ex, ext_at i _ hx, ext_at i _ hx, Rotations.total, Rotations.total, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [amp, (N.chart i).fixed g _ hx, t, mul_pow, inv_pow, Real.sq_sqrt (one_pos.trans_le (one_le_sqt N p)).le, mul_comm]
    · push Not at ex
      rw [ext_none i _ ex, ext_none i _ ex, mul_zero]
  simp only [e]
  have m (i : N.ι) : ∑ᶠ g : Γ, (sqt N p)⁻¹*N.ext i (fun x => bump₂ W x^2) (g⁻¹ • p) =
      (sqt N p)⁻¹*N.av (1 : Γ →* (ℝ →L[ℝ] ℝ)) i (fun x => bump₂ W x^2) p :=
    (mul_finsum' _ _ (N.av_support (ρ := (1 : Γ →* (ℝ →L[ℝ] ℝ))) i (fun x => bump₂ W x^2) p)).symm
  simp only [m]
  rw [← Finset.mul_sum]
  exact inv_mul_cancel₀ T0
end Net

theorem pairK_symm {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (a : W → ℝ) (B : W → W →L[ℝ] W) (h : ℝ) (z z' : W) :
    pairK a B h z z' = pairK a B h z' z := by
  have e : h⁻¹ • (z'-z) = -(h⁻¹ • (z-z')) := by module
  rw [pairK, pairK, e, map_neg, smul_neg, inner_neg_neg, mul_comm (a z), add_comm (B z)]

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {A : ClosedHermitianForm Γ X} (s : A.Scale)

/-- The metric in a small chart. -/
def Bm (p : X) (z : A.E) : A.E →L[ℝ] A.E := Ring.inverse (s.metric p z)

theorem metric_unit (p : X) {z : A.E} (hz : z ∈ ball (0 : A.E) 4) : IsUnit (s.metric p z) := by
  have d := s.metric_det (q := p) hz
  have u : IsUnit (s.metric p z).toLinearMap := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr d)
  exact (ContinuousLinearMap.isUnit_iff_bijective).mpr ((Module.End.isUnit_iff _).mp u)

theorem Bm_left (p : X) {z : A.E} (hz : z ∈ ball (0 : A.E) 4) (v : A.E) : Bm s p z (s.metric p z v) = v :=
  congrArg (fun T : A.E →L[ℝ] A.E => T v) (Ring.inverse_mul_cancel _ (metric_unit s p hz))

theorem Bm_right (p : X) {z : A.E} (hz : z ∈ ball (0 : A.E) 4) (v : A.E) : s.metric p z (Bm s p z v) = v :=
  congrArg (fun T : A.E →L[ℝ] A.E => T v) (Ring.mul_inverse_cancel _ (metric_unit s p hz))

theorem Bm_smooth (p : X) : ContDiffOn ℝ ∞ (Bm s p) (ball 0 4) := fun z hz => by
  obtain ⟨u, hu⟩ := metric_unit s p hz
  have h₁ : ContDiffAt ℝ ∞ (Ring.inverse : (A.E →L[ℝ] A.E) → _) (s.metric p z) := by rw [← hu]; exact contDiffAt_ringInverse ℝ u
  exact (h₁.comp z ((s.metric_smooth p).contDiffAt (isOpen_ball.mem_nhds hz))).contDiffWithinAt

/-- The metric is bounded below in a small chart. -/
theorem Bm_low (i : s.net.ι) : ∃ c, 0 < c ∧ ∀ z ∈ closedBall (0 : A.E) 3, ∀ v, c*‖v‖^2 ≤ ⟪Bm s (s.centre i) z v, v⟫ := by
  have δ0 := s.pos (s.centre i)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : A.E) 3).exists_bound_of_continuousOn
    ((s.metric_smooth (s.centre i)).continuousOn.mono three_sub)
  have M0 : 0 < M+1 := by linarith [(norm_nonneg _).trans (hM 0 (mem_closedBall_self (by norm_num)))]
  refine ⟨3/4*(s.δ (s.centre i)^2)⁻¹/(M+1)^2, by positivity, fun z hz v => ?_⟩
  set w := Bm s (s.centre i) z v
  have e : s.metric (s.centre i) z w = v := Bm_right s _ (three_sub hz) v
  have l : 3/4*‖w‖^2 ≤ ⟪re (A.a (s.centre i) (s.δ (s.centre i) • z)) w, w⟫ := (s.net.mild i).low z hz w
  have l' : (s.δ (s.centre i)^2)⁻¹*⟪re (A.a (s.centre i) (s.δ (s.centre i) • z)) w, w⟫ = ⟪w, v⟫ := by
    rw [← real_inner_smul_left, real_inner_comm, ← e]; rfl
  rw [← l']
  have n : ‖v‖ ≤ (M+1)*‖w‖ := by
    rw [← e]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    linarith [hM z hz]
  have n2 : ‖v‖^2 ≤ (M+1)^2*‖w‖^2 := by rw [← mul_pow]; gcongr
  calc 3/4*(s.δ (s.centre i)^2)⁻¹/(M+1)^2*‖v‖^2 ≤ 3/4*(s.δ (s.centre i)^2)⁻¹/(M+1)^2*((M+1)^2*‖w‖^2) := by gcongr
    _ = (s.δ (s.centre i)^2)⁻¹*(3/4*‖w‖^2) := by field_simp
    _ ≤ _ := by gcongr

/-- The kernel of width `h`. -/
def heat (h : ℝ) : Ker s.net where
  F i := pairK (amp s.net i) (Bm s (s.centre i)) h
  cont i := by
    have cB : ContinuousOn (Bm s (s.centre i)) (ball 0 4) := (Bm_smooth s _).continuousOn
    have ca := (amp_smooth s.net i).continuous
    have c₁ : ContinuousOn (fun x : A.E × A.E => Bm s (s.centre i) x.1) (ball 0 4 ×ˢ ball 0 4) :=
      cB.comp continuous_fst.continuousOn fun _ h => h.1
    have c₂ : ContinuousOn (fun x : A.E × A.E => Bm s (s.centre i) x.2) (ball 0 4 ×ˢ ball 0 4) :=
      cB.comp continuous_snd.continuousOn fun _ h => h.2
    refine glue (S := closedBall 0 3 ×ˢ closedBall 0 3) (isClosed_closedBall.prod isClosed_closedBall) (isOpen_ball.prod isOpen_ball)
      (prod_mono three_sub three_sub) (k := fun x : A.E × A.E => amp s.net i x.1*amp s.net i x.2) (by fun_prop) (fun x hx => ?_) ?_
    · rw [mem_prod, not_and_or] at hx
      exact hx.elim (fun h => by rw [amp_off _ i h, zero_mul]) fun h => by rw [amp_off _ i h, mul_zero]
    · refine bell_smooth.continuous.comp_continuousOn (continuous_inner.comp_continuousOn (ContinuousOn.prodMk ?_ (by fun_prop)))
      refine ((c₁.add c₂).clm_apply (by fun_prop)).const_smul _
  nonneg i z z' := mul_nonneg (mul_nonneg (amp_nonneg _ i z) (amp_nonneg _ i z')) (bell_nonneg _)
  symm i z z' := pairK_symm _ _ h z z'
  off i z z' hz := by rw [pairK, amp_off _ i hz, zero_mul, zero_mul]

/-- The invariant density. -/
def cur : s.net.Current := s.current
  { val := fun _ _ => 0
    smooth := fun _ => contDiffOn_const
    law := fun _ _ _ _ _ _ _ _ _ => (ContinuousLinearMap.zero_comp _).symm }
end HarmonicMaps
