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

public import LeanK6.Rigidity.HarmonicForms.Stokes

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The integral of a divergence over the quotient

The computation of `Current.vanish_aux` without a condition on the sign: the
integral of the divergence of an invariant one-form is zero. -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.Net
open scoped ContDiff

section Net
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {W : Type} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  {N : Net Γ X W}

theorem current_total (C : N.Current) : (∀ i, Bump fun x => N.χ i x*(C.D i x*C.f (N.c i x))) ∧
    ∑ i, ∫ x, N.χ i x*(C.D i x*C.f (N.c i x)) = 0 := by
  have sub : ∀ x, x ∉ closedBall (0 : W) 3 → x ∉ closedBall (0 : W) 2 := fun x hx h2 =>
    hx (closedBall_subset_closedBall (by norm_num) h2)
  have hχ : ∀ i, Bump (N.χ i) := fun i => ⟨N.χ_smooth i,fun x hx => N.χ_off i (sub x hx)⟩
  let k : N.ι → W → ℝ := fun i x => (C.D i x)⁻¹*fderiv ℝ (N.χ i) x (C.Z i x)
  have dχ : ∀ i x, x ∉ closedBall (0 : W) 3 → fderiv ℝ (N.χ i) x = 0 := fun i x hx => by
    rw [(N.χ_near i (sub x hx)).fderiv_eq]; simp
  have sχ : ∀ i, ContDiff ℝ ∞ (fderiv ℝ (N.χ i)) := fun i =>
    (N.χ_smooth i).fderiv_right (by simp)
  have sk' : ∀ i, ContDiffOn ℝ ∞ (fun x => fderiv ℝ (N.χ i) x (C.Z i x)) (ball 0 4) := fun i =>
    (sχ i).contDiffOn.clm_apply (C.sZ i)
  have bk : ∀ i, Bump (k i) := fun i => bump_of
    (((C.sD i).inv fun x hx => (C.pos i x hx).ne').mul (sk' i)) fun x hx => by
      change (C.D i x)⁻¹*fderiv ℝ (N.χ i) x (C.Z i x) = 0
      rw [dχ i x hx,zero_apply,mul_zero]
  have bZ : ∀ i, Bump (fun x => N.χ i x • C.Z i x) := fun i => bump_of
    ((N.χ_smooth i).contDiffOn.smul (C.sZ i)) fun x hx => by rw [(hχ i).2 x hx,zero_smul]
  have sf : ∀ i, ContDiffOn ℝ ∞ (fun x => trL W (fderiv ℝ (C.Z i) x)) (ball 0 4) := fun i =>
    (trL W).contDiff.comp_contDiffOn (smooth_fderiv isOpen_ball (C.sZ i))
  -- the divergence of the localized vector field
  have split : ∀ i x, trL W (fderiv ℝ (fun x => N.χ i x • C.Z i x) x) =
      N.χ i x*trL W (fderiv ℝ (C.Z i) x)+k i x*C.D i x := by
    intro i x
    by_cases hx : x ∈ closedBall (0 : W) 3
    · have hx' : x ∈ ball (0 : W) 4 := closedBall_subset_ball (by norm_num) hx
      have d₁ := ((N.χ_smooth i).contDiffAt (x := x)).differentiableAt (by simp)
      have d₂ := ((C.sZ i).contDiffAt (isOpen_ball.mem_nhds hx')).differentiableAt (by simp)
      rw [(d₁.hasFDerivAt.fun_smul d₂.hasFDerivAt).fderiv,map_add,map_smul,trL_rank,smul_eq_mul]
      have := (C.pos i x hx').ne'
      change _ = _+(C.D i x)⁻¹*fderiv ℝ (N.χ i) x (C.Z i x)*C.D i x
      field_simp
    · rw [((bZ i).off hx).fderiv_eq,(bk i).2 x hx,(hχ i).2 x hx]
      simp
  have i₁ : ∀ i, Integrable fun x => N.χ i x*trL W (fderiv ℝ (C.Z i) x) := fun i =>
    ((hχ i).times (sf i)).integrable
  have i₂ : ∀ i, Integrable fun x => k i x*C.D i x := fun i => ((bk i).times (C.sD i)).integrable
  have s₁ : ∀ i, ∫ x, N.χ i x*trL W (fderiv ℝ (C.Z i) x) = -∫ x, k i x*C.D i x := by
    intro i
    have h := (bZ i).divergence
    rw [integral_congr_ae (Eventually.of_forall (split i)),integral_add (i₁ i) (i₂ i)] at h
    linarith
  -- the boundary terms cancel
  have one : (fun _ : X => (1 : ℝ)) ∈ N.sect (1 : Γ →* (ℝ →L[ℝ] ℝ)) :=
    ⟨fun i => contDiffOn_const,fun g p => rfl⟩
  have part : ∀ i, N.part i (fun _ : X => (1 : ℝ)) = N.χ i := fun i => funext fun x => by
    rw [Net.part,smul_eq_mul,mul_one]
  have unit : ∀ p, ∑ i, N.av (1 : Γ →* (ℝ →L[ℝ] ℝ)) i (N.χ i) p = 1 := fun p => by
    have h := sum_part one p
    simp_rw [part] at h
    exact h
  have sm : ∀ (i j : N.ι) {u v : W → ℝ}, Bump u → Bump v →
      Integrable fun y => v y*N.av (1 : Γ →* (ℝ →L[ℝ] ℝ)) i u (N.c j y)*C.D j y :=
    fun i j u v hu hv => ((hv.times ((av_mem hu).1 j)).times (C.sD j)).integrable
  have s₂ : ∑ j, ∫ y, k j y*C.D j y = 0 := by
    have e : ∀ j, ∫ y, k j y*C.D j y =
        ∑ i, ∫ x, N.χ i x*N.av (1 : Γ →* (ℝ →L[ℝ] ℝ)) j (k j) (N.c i x)*C.D i x := by
      intro j
      simp_rw [← C.unfold _ j (hχ _) (bk j)]
      rw [← integral_finsetSum _ fun i _ => sm i j (hχ i) (bk j)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      beta_reduce
      rw [← Finset.sum_mul,← Finset.mul_sum,unit,mul_one]
    simp_rw [e]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← integral_finsetSum _ fun j _ => sm j i (bk j) (hχ i)]
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (integral_zero' _ _)
    rw [← Finset.sum_mul,← Finset.mul_sum]
    by_cases hx : x ∈ ball (0 : W) 4
    · rw [C.sum_flow hχ i hx,mul_zero,zero_mul]; rfl
    · rw [(hχ i).2 x fun h3 => hx (closedBall_subset_ball (by norm_num) h3),zero_mul,zero_mul]; rfl
  have eq : ∀ i, (fun x => N.χ i x*(C.D i x*C.f (N.c i x))) = fun x => N.χ i x*trL W (fderiv ℝ (C.Z i) x) := fun i => by
    funext x
    by_cases hx : x ∈ ball (0 : W) 4
    · rw [C.div i x hx]
    · rw [(hχ i).2 x fun h3 => hx (closedBall_subset_ball (by norm_num) h3),zero_mul,zero_mul]
  simp_rw [eq]
  refine ⟨fun i => (hχ i).times (sf i),?_⟩
  simp_rw [s₁]
  rw [Finset.sum_neg_distrib,s₂,neg_zero]
end Net

attribute [local instance] InnerProductSpace.complexToReal
variable {Γ X : Type} [Group Γ] [MulAction Γ X]

/-- The weights by which invariant functions are integrated over the quotient. -/
structure Weights (K : ClosedHermitianForm Γ X) [MeasurableSpace K.E] [BorelSpace K.E] where
  ι : Type
  [fin : Fintype ι]
  q : ι → X
  δ : ι → ℝ
  pos : ∀ i, 0 < δ i
  wgt : ι → K.E → ℝ
  nonneg : ∀ i x, 0 ≤ wgt i x
  cont : ∀ i, Continuous (wgt i)
  comp : ∀ i, HasCompactSupport (wgt i)
  mem : ∀ i x, wgt i x ≠ 0 → δ i • x ∈ ball (0 : K.E) (K.r (q i))
  cover : ∀ p, ∃ (g : Γ) (i : ι) (x : K.E), 0 < wgt i x ∧ g • K.c (q i) (δ i • x) = p
  div_cont : ∀ (Y : K.OneForm) i, Continuous fun x => wgt i x*Y.div (K.c (q i) (δ i • x))
  div_zero : ∀ Y : K.OneForm, ∑ i, ∫ x, wgt i x*Y.div (K.c (q i) (δ i • x)) = 0

attribute [instance] Weights.fin

theorem exists_weights (K : ClosedHermitianForm Γ X) [MeasurableSpace K.E] [BorelSpace K.E] : Nonempty (Weights K) := by
  obtain ⟨s⟩ := K.exists_scale
  have hχ : ∀ i, Bump (s.net.χ i) := fun i => ⟨s.net.χ_smooth i,fun x hx => s.net.χ_off i fun h2 =>
    hx (closedBall_subset_closedBall (by norm_num) h2)⟩
  have big : ∀ i x, s.net.χ i x ≠ 0 → x ∈ ball (0 : K.E) 4 := fun i x h => by
    by_contra n
    exact h ((hχ i).2 x fun h3 => n (closedBall_subset_ball (by norm_num) h3))
  have b : ∀ i, Bump fun x => s.net.χ i x*dens (s.metric (s.centre i) x) := fun i => (hχ i).times fun x hx =>
    ((dens_smooth (s.metric_det hx)).comp x ((s.metric_smooth (s.centre i)).contDiffAt (isOpen_ball.mem_nhds hx))).contDiffWithinAt
  have t := fun Y : K.OneForm => current_total (s.current Y)
  exact ⟨{
    ι := s.net.ι
    q := s.centre
    δ := fun i => s.δ (s.centre i)
    pos := fun i => s.pos _
    wgt := fun i x => s.net.χ i x*dens (s.metric (s.centre i) x)
    nonneg := fun i x => by
      by_cases h : s.net.χ i x = 0
      · rw [h,zero_mul]
      · exact mul_nonneg (s.net.χ_nonneg i x) (dens_pos (s.metric_det (big i x h))).le
    cont := fun i => (b i).1.continuous
    comp := fun i => (b i).compact
    mem := fun i x h => s.maps _ (big i x fun z => h (by rw [z,zero_mul]))
    cover := fun p => by
      obtain ⟨g,i,x,hx,e⟩ := s.net.cover p
      refine ⟨g,i,x,mul_pos ?_ (dens_pos (s.metric_det (ball_subset_ball (by norm_num) hx))),e⟩
      rw [χ,(bump₁ K.E).one_of_mem_closedBall (ball_subset_closedBall hx),one_mul]
      exact inv_pos.mpr (zero_lt_one.trans_le (s.net.one_le_total _))
    div_cont := fun Y i => by
      have := ((t Y).1 i).1.continuous
      simp_rw [← mul_assoc] at this
      exact this
    div_zero := fun Y => by
      have := (t Y).2
      simp_rw [← mul_assoc] at this
      exact this }⟩
end HarmonicMaps
