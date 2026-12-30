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

public import LeanK6.SphereIntegrality.HarmonicMaps.Kernel

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The integral over the pairs is the integral of the operator

If the value of the operator of a symmetric kernel on `H (x, ·)` at `x` is not
negative at all points then the integral of `H` over the pairs is not negative. -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.Net
open scoped ContDiff

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {N : Net Γ X W}

/-- A translate of a continuous function supported in a chart is continuous in the other charts. -/
theorem piece_cont {i j : N.ι} {g : Γ} {h : W → ℝ} (ch : Continuous h) (off : ∀ x ∉ closedBall (0 : W) 3, h x = 0) :
    ContinuousOn (fun z => N.ext i h (g⁻¹ • N.c j z)) (ball 0 4) := by
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  by_cases ex : ∃ x ∈ closedBall (0 : W) 3, N.c j y = g • N.c i x
  · obtain ⟨x, hx, e⟩ := ex
    obtain ⟨φ, U, oU, yU, -, -, sφ, maps, eq, -⟩ := N.change i j g x (three_sub hx) y hy e
    have cc : Continuous ((N.chart i).total h) := continuous_finsetSum _ fun a _ =>
      ch.comp ((N.chart i).turn a).continuous
    refine (cc.continuousAt.comp (sφ.continuousOn.continuousAt (oU.mem_nhds yU))).congr ?_
    filter_upwards [oU.mem_nhds yU] with z hz using (ext_translate (maps hz) (eq z hz)).symm
  · push Not at ex
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [N.closed i j g y hy ex] with z hz
    by_cases e : ∃ x ∈ ball (0 : W) 4, N.c i x = g⁻¹ • N.c j z
    · obtain ⟨x, hx, ex⟩ := e
      rw [← ex, ext_at i h hx]
      exact ((N.chart i).total_zero off (fun h3 => hz x h3 (by rw [ex, smul_inv_smul]))).symm
    · push Not at e
      exact (ext_none i h e).symm

/-- The weights of the partition of unity have sum one. -/
theorem weight_sum (i : N.ι) {x : W} : ∑ j, ∑ᶠ g : Γ, N.ext j (N.χ j) (g⁻¹ • N.c i x) = 1 := by
  have m : (fun _ : X => (1 : ℝ)) ∈ N.sect (1 : Γ →* (ℝ →L[ℝ] ℝ)) := ⟨fun _ => contDiffOn_const, fun _ _ => rfl⟩
  have h := sum_part m (N.c i x)
  have e (j : N.ι) : N.part j (fun _ : X => (1 : ℝ)) = N.χ j := funext fun x => by rw [part, smul_eq_mul, mul_one]
  simp only [e] at h
  exact h

variable [MeasurableSpace W] [BorelSpace W] (K : Ker N) (C : N.Current) {H : X → X → ℝ}

/-- The integral of the kernel at one point. -/
def Ker.fibre (H : X → X → ℝ) (i : N.ι) (z : W) : ℝ := K.seg C i (fun z' => H (N.c i z) (N.c i z')) z

theorem Ker.fibre_off (i : N.ι) {z : W} (h : z ∉ closedBall (0 : W) 3) : K.fibre C H i z = 0 := K.seg_off C i _ h

theorem Ker.fibre_cont (hH : Inv N H) (i : N.ι) : Continuous (K.fibre C H i) := by
  let k : W → W → ℝ := fun z z' => K.F i z z'*(H (N.c i z) (N.c i z')*C.D i z')
  have ck : Continuous (Function.uncurry k) := by
    refine glue (S := closedBall 0 3 ×ˢ closedBall 0 3) (isClosed_closedBall.prod isClosed_closedBall) (isOpen_ball.prod isOpen_ball)
      (prod_mono three_sub three_sub) (K.cont i) (fun p hp => ?_) ((hH.cont i).mul ?_)
    · rw [mem_prod, not_and_or] at hp
      exact hp.elim (K.off i _ _) (K.off' i _ _)
    · exact (C.sD i).continuousOn.comp continuous_snd.continuousOn fun _ h => h.2
  have e : K.fibre C H i = fun z => ∫ z' in closedBall (0 : W) 3, k z z' := by
    funext z
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z' hz' => ?_).symm
    simp only [k, K.off' i z z' hz', zero_mul]
  rw [e]
  exact continuous_parametric_integral_of_continuous ck (isCompact_closedBall _ _)

/-- The operator in a chart. -/
theorem Ker.op_fibre (hH : Inv N H) (j : N.ι) {y : W} (hy : y ∈ ball (0 : W) 4) :
    K.op C (H (N.c j y)) (N.c j y) = ∑ i, ∑ g ∈ (N.finite i j).toFinset, N.ext i (K.fibre C H i) (g⁻¹ • N.c j y) := by
  rw [K.op_sum C (S := fun i => (N.finite i j).toFinset) _ fun i g ⟨z, hz, e⟩ => by
    rw [Set.Finite.coe_toFinset]; exact ⟨z, hz, y, hy, e⟩]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g hg => ?_
  by_cases ex : ∃ z ∈ ball (0 : W) 4, N.c i z = g⁻¹ • N.c j y
  · obtain ⟨z, hz, e⟩ := ex
    have e' : N.c j y = g • N.c i z := by rw [e, smul_inv_smul]
    rw [← e, ext_at i _ hz, ext_at i _ hz, e']
    refine Finset.sum_congr rfl fun a _ => ?_
    change K.seg C i _ ((N.chart i).turn a z) = K.fibre C H i ((N.chart i).turn a z)
    unfold Ker.fibre
    rw [(N.chart i).fixed a z hz]
    simp only [hH.inv]
  · push Not at ex
    rw [ext_none i _ ex, ext_none i _ ex]

theorem chart_weight (i : N.ι) {k : W → ℝ} (ck : Continuous k)
    (e : ∀ x ∉ closedBall (0 : W) 3, k x = 0) : Rotations.Weight (C.D i) k :=
  ⟨ck,(C.sD i).continuousOn,HasCompactSupport.intro (isCompact_closedBall _ _) e,
    fun x hx => e x (fun h => hx (three_sub h)),
    int_three (glue isClosed_closedBall isOpen_ball three_sub ck e (C.sD i).continuousOn)
      (fun x hx => by rw [e x hx,zero_mul])⟩

theorem chart_swap (i j : N.ι) (g : Γ) {h k : W → ℝ} (ch : Continuous h) (ck : Continuous k)
    (ho : ∀ x ∉ closedBall (0 : W) 3, h x = 0) (ko : ∀ x ∉ closedBall (0 : W) 3, k x = 0) :
    ∫ y, k y*N.ext i h (g⁻¹ • N.c j y)*C.D j y = ∫ x, h x*N.ext j k (g • N.c i x)*C.D i x :=
  (N.chart j).swap (N.chart i) g (C.compatible i j g) (C.compatible j i g⁻¹)
    (chart_weight C j ck ko) (chart_weight C i ch ho)

theorem Ker.J_unfold (hH : Inv N H) : K.J C H = ∑ j, ∫ y, N.χ j y*K.op C (H (N.c j y)) (N.c j y)*C.D j y := by
  have cχ (j : N.ι) : Continuous (N.χ j) := (N.χ_smooth j).continuous
  have oχ (j : N.ι) : ∀ x ∉ closedBall (0 : W) 3, N.χ j x = 0 := fun x hx =>
    N.χ_off j fun h => hx (closedBall_subset_closedBall (by norm_num) h)
  have cf := fun i => K.fibre_cont C hH i
  have of := fun i x (hx : x ∉ closedBall (0 : W) 3) => K.fibre_off C (H := H) i hx
  have il (i j : N.ι) (g : Γ) : Integrable fun y => N.χ j y*N.ext i (K.fibre C H i) (g⁻¹ • N.c j y)*C.D j y := by
    have c := glue isClosed_closedBall isOpen_ball three_sub (cχ j) (oχ j)
      ((piece_cont (g := g) (i := i) (j := j) (cf i) (of i)).mul (C.sD j).continuousOn)
    replace c := c.congr fun y => (mul_assoc _ _ _).symm
    refine int_three c fun y hy => ?_
    rw [oχ j y hy, zero_mul, zero_mul]
  have ir (i j : N.ι) (g : Γ) : Integrable fun x => K.fibre C H i x*N.ext j (N.χ j) (g • N.c i x)*C.D i x := by
    have p := piece_cont (N := N) (i := j) (j := i) (g := g⁻¹) (cχ j) (oχ j)
    rw [inv_inv] at p
    have c := glue isClosed_closedBall isOpen_ball three_sub (cf i) (of i) (p.mul (C.sD i).continuousOn)
    replace c := c.congr fun y => (mul_assoc _ _ _).symm
    refine int_three c fun y hy => ?_
    rw [of i y hy, zero_mul, zero_mul]
  have l (j : N.ι) : ∫ y, N.χ j y*K.op C (H (N.c j y)) (N.c j y)*C.D j y =
      ∑ i, ∑ g ∈ (N.finite i j).toFinset, ∫ x, K.fibre C H i x*N.ext j (N.χ j) (g • N.c i x)*C.D i x := by
    simp only [← chart_swap C _ j _ (cf _) (cχ j) (of _) (oχ j)]
    rw [← Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun g _ => il i j g,
      ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun g _ => il i j g]
    refine integral_congr_ae (.of_forall fun y => ?_)
    beta_reduce
    by_cases hy : y ∈ ball (0 : W) 4
    · rw [K.op_fibre C hH j hy, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    · simp only [oχ j y fun h => hy (three_sub h), zero_mul, Finset.sum_const_zero]
  simp only [l]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun g _ => ir i j g,
    ← integral_finsetSum _ fun j _ => integrable_finsetSum _ fun g _ => ir i j g]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  by_cases hx : x ∈ ball (0 : W) 4
  · have s := weight_sum (N := N) i (x := x)
    have e (j : N.ι) : ∑ᶠ g : Γ, N.ext j (N.χ j) (g⁻¹ • N.c i x) = ∑ g ∈ (N.finite i j).toFinset, N.ext j (N.χ j) (g • N.c i x) := by
      rw [← finsum_comp_equiv (Equiv.inv Γ)]
      simp only [Equiv.inv_apply, inv_inv]
      refine finsum_eq_sum_of_support_subset _ fun g hg => ?_
      rw [Set.Finite.coe_toFinset]
      by_contra no
      exact hg (ext_none j _ fun y hy e => no ⟨x, hx, y, hy, e⟩)
    simp only [e] at s
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    rw [s, mul_one]; rfl
  · have := of i x fun h => hx (three_sub h)
    simp only [this, zero_mul, Finset.sum_const_zero]
    change K.fibre C H i x*_ = 0
    rw [this, zero_mul]

theorem Ker.J_nonneg (hH : Inv N H) (h : ∀ x, 0 ≤ K.op C (H x) x) : 0 ≤ K.J C H := by
  rw [K.J_unfold C hH]
  refine Finset.sum_nonneg fun j _ => integral_nonneg fun y => ?_
  by_cases hy : y ∈ ball (0 : W) 4
  · exact mul_nonneg (mul_nonneg (N.χ_nonneg j y) (h _)) (C.pos j y hy).le
  · change 0 ≤ N.χ j y*_*_
    rw [N.χ_off j fun h => hy (closedBall_subset_ball (by norm_num) h), zero_mul, zero_mul]
end HarmonicMaps
