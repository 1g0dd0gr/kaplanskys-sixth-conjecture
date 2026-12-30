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

public import LeanK6.Rigidity.HarmonicForms.Unfold
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Symmetric kernels on a compact quotient

A symmetric kernel in the charts of the net gives an operator on the functions
on the manifold, which commutes with the group, and an integral over the pairs
of points modulo the group, which does not change when the two points are
exchanged. -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.Net
open scoped ContDiff

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem three_sub : closedBall (0 : W) 3 ⊆ ball 0 4 := closedBall_subset_ball (by norm_num)

/-- A product with a function supported in the ball of radius three is continuous. -/
theorem glue {P : Type*} [TopologicalSpace P] {S O : Set P} (cS : IsClosed S) (oO : IsOpen O) (SO : S ⊆ O) {k u : P → ℝ}
    (ck : Continuous k) (off : ∀ x ∉ S, k x = 0) (cu : ContinuousOn u O) : Continuous fun x => k x*u x := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ S
  · exact ck.continuousAt.mul (cu.continuousAt (oO.mem_nhds (SO hx)))
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [cS.isOpen_compl.mem_nhds hx] with y hy
    rw [off y hy, zero_mul]

variable (N : Net Γ X W)

/-- Continuity in the charts. -/
def Cts {Y : Type*} [TopologicalSpace Y] (f : X → Y) : Prop := ∀ (i : N.ι) (g : Γ), ContinuousOn (fun z => f (g • N.c i z)) (ball 0 4)

theorem Cts.comp {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y} (hf : Cts N f) {k : Y → Z} (hk : Continuous k) :
    Cts N fun x => k (f x) := fun i g => hk.comp_continuousOn (hf i g)

theorem Cts.const {Y : Type*} [TopologicalSpace Y] (a : Y) : Cts N fun _ : X => a := fun _ _ => continuousOn_const

/-- A symmetric kernel in the charts. -/
structure Ker where
  F : N.ι → W → W → ℝ
  cont : ∀ i, Continuous fun x : W × W => F i x.1 x.2
  nonneg : ∀ i z z', 0 ≤ F i z z'
  symm : ∀ i z z', F i z z' = F i z' z
  off : ∀ i z z', z ∉ closedBall (0 : W) 3 → F i z z' = 0

variable {N}
theorem Ker.off' (K : Ker N) (i : N.ι) (z z' : W) (h : z' ∉ closedBall (0 : W) 3) : K.F i z z' = 0 := by rw [K.symm, K.off i _ _ h]

variable [MeasurableSpace W] [BorelSpace W]

theorem int_three {k : W → ℝ} (ck : Continuous k) (off : ∀ x ∉ closedBall (0 : W) 3, k x = 0) : Integrable k :=
  ck.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : W) 3) off)

variable (K : Ker N) (C : N.Current)

/-- The integral of a function for the kernel in one chart. -/
def Ker.seg (i : N.ι) (u : W → ℝ) (z : W) : ℝ := ∫ z', K.F i z z'*(u z'*C.D i z')

theorem Ker.seg_cont (i : N.ι) {u : W → ℝ} (cu : ContinuousOn u (ball 0 4)) (z : W) : Continuous fun z' => K.F i z z'*(u z'*C.D i z') :=
  glue isClosed_closedBall isOpen_ball three_sub ((K.cont i).comp (by fun_prop : Continuous fun z' : W => (z, z')))
    (K.off' i z) (cu.mul (C.sD i).continuousOn)

theorem Ker.seg_int (i : N.ι) {u : W → ℝ} (cu : ContinuousOn u (ball 0 4)) (z : W) : Integrable fun z' => K.F i z z'*(u z'*C.D i z') :=
  int_three (K.seg_cont C i cu z) fun z' h => by rw [K.off' i z z' h, zero_mul]

theorem Ker.seg_off (i : N.ι) (u : W → ℝ) {z : W} (h : z ∉ closedBall (0 : W) 3) : K.seg C i u z = 0 := by
  simp only [Ker.seg, K.off i z _ h, zero_mul, integral_zero]

theorem Ker.seg_add (i : N.ι) {u v : W → ℝ} (cu : ContinuousOn u (ball 0 4)) (cv : ContinuousOn v (ball 0 4)) (z : W) :
    K.seg C i (fun z => u z+v z) z = K.seg C i u z+K.seg C i v z := by
  rw [Ker.seg, Ker.seg, Ker.seg, ← integral_add (K.seg_int C i cu z) (K.seg_int C i cv z)]
  exact integral_congr_ae (.of_forall fun z' => by ring)

theorem Ker.seg_mul (i : N.ι) (a : ℝ) (u : W → ℝ) (z : W) : K.seg C i (fun z => a*u z) z = a*K.seg C i u z := by
  rw [Ker.seg, Ker.seg, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun z' => by ring)

theorem Ker.seg_mono (i : N.ι) {u v : W → ℝ} (cu : ContinuousOn u (ball 0 4)) (cv : ContinuousOn v (ball 0 4))
    (h : ∀ z ∈ closedBall (0 : W) 3, u z ≤ v z) (z : W) : K.seg C i u z ≤ K.seg C i v z := by
  refine integral_mono (K.seg_int C i cu z) (K.seg_int C i cv z) fun z' => ?_
  by_cases h3 : z' ∈ closedBall (0 : W) 3
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h z' h3) (C.pos i z' (three_sub h3)).le) (K.nonneg i z z')
  · simp only [K.off' i z z' h3, zero_mul, le_refl]

/-- The operator of a kernel. -/
def Ker.op (f : X → ℝ) (x : X) : ℝ := ∑ i, ∑ᶠ g : Γ, N.ext i (K.seg C i fun z' => f (g • N.c i z')) (g⁻¹ • x)

variable (N) in
/-- The elements of the group which move a chart to a point. -/
def Hit (i : N.ι) (x : X) : Set Γ := {g | ∃ z ∈ ball (0 : W) 4, x = g • N.c i z}

omit [MeasurableSpace W] [BorelSpace W] in
theorem hit_finite (i : N.ι) (x : X) : (Hit N i x).Finite := by
  obtain ⟨g', j, y, hy, rfl⟩ := N.cover x
  refine ((N.finite i j).image fun g => g'*g).subset ?_
  rintro g ⟨z, hz, e⟩
  refine ⟨g'⁻¹*g, ⟨z, hz, y, ball_subset_ball (by norm_num) hy, ?_⟩, mul_inv_cancel_left _ _⟩
  rw [mul_smul, ← e, inv_smul_smul]

omit [MeasurableSpace W] [BorelSpace W] in
theorem ext_hit {i : N.ι} {g : Γ} {x : X} (h : g ∉ Hit N i x) (u : W → ℝ) : N.ext i u (g⁻¹ • x) = 0 :=
  ext_none i u fun z hz e => h ⟨z, hz, by rw [e, smul_inv_smul]⟩

theorem Ker.op_sum (f : X → ℝ) {x : X} {S : N.ι → Finset Γ} (hS : ∀ i, Hit N i x ⊆ S i) :
    K.op C f x = ∑ i, ∑ g ∈ S i, N.ext i (K.seg C i fun z' => f (g • N.c i z')) (g⁻¹ • x) :=
  Finset.sum_congr rfl fun i _ => finsum_eq_sum_of_support_subset _ fun g hg => by
    by_contra no
    exact hg (ext_hit (fun h => no (hS i h)) _)

variable (N) in
/-- The points which are seen from a point. -/
def Seen (x : X) : Set X := {y | ∃ i, ∃ g ∈ Hit N i x, ∃ z ∈ closedBall (0 : W) 3, y = g • N.c i z}

variable {f f' : X → ℝ}

theorem Ker.op_add (hf : Cts N f) (hf' : Cts N f') (x : X) : K.op C (fun x => f x+f' x) x = K.op C f x+K.op C f' x := by
  have S (i : N.ι) : Hit N i x ⊆ (hit_finite i x).toFinset := (Set.Finite.coe_toFinset _).ge
  rw [K.op_sum C _ S, K.op_sum C _ S, K.op_sum C _ S, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g hg => ?_
  obtain ⟨z, hz, e⟩ := (hit_finite i x).mem_toFinset.mp hg
  rw [e, inv_smul_smul, ext_at i _ hz, ext_at i _ hz, ext_at i _ hz, Rotations.total, Rotations.total,
    Rotations.total, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => K.seg_add C i (hf i g) (hf' i g) _

theorem Ker.op_mul (a : ℝ) (f : X → ℝ) (x : X) : K.op C (fun x => a*f x) x = a*K.op C f x := by
  have S (i : N.ι) : Hit N i x ⊆ (hit_finite i x).toFinset := (Set.Finite.coe_toFinset _).ge
  rw [K.op_sum C _ S, K.op_sum C _ S, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  obtain ⟨z, hz, e⟩ := (hit_finite i x).mem_toFinset.mp hg
  rw [e, inv_smul_smul, ext_at i _ hz, ext_at i _ hz, Rotations.total, Rotations.total, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => K.seg_mul C i _ _ _

theorem Ker.op_mono (hf : Cts N f) (hf' : Cts N f') {x : X} (h : ∀ y ∈ Seen N x, f y ≤ f' y) : K.op C f x ≤ K.op C f' x := by
  have S (i : N.ι) : Hit N i x ⊆ (hit_finite i x).toFinset := (Set.Finite.coe_toFinset _).ge
  rw [K.op_sum C _ S, K.op_sum C _ S]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun g hg => ?_
  have hg' := (hit_finite i x).mem_toFinset.mp hg
  obtain ⟨z, hz, e⟩ := hg'
  rw [e, inv_smul_smul, ext_at i _ hz, ext_at i _ hz]
  refine Finset.sum_le_sum fun _ _ => ?_
  exact K.seg_mono C i (hf i g) (hf' i g) (fun z' hz' => h _ ⟨i, g, ⟨z, hz, e⟩, z', hz', rfl⟩) _

theorem Ker.op_move (f : X → ℝ) (g₀ : Γ) (x : X) : K.op C f (g₀ • x) = K.op C (fun y => f (g₀ • y)) x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← finsum_comp_equiv (Equiv.mulLeft g₀)]
  refine finsum_congr fun g => ?_
  change N.ext i (K.seg C i fun z' => f ((g₀*g) • N.c i z')) ((g₀*g)⁻¹ • g₀ • x) = _
  rw [mul_inv_rev, mul_smul, inv_smul_smul]
  simp only [mul_smul]

/-- The integral over the pairs of points. -/
def Ker.J (H : X → X → ℝ) : ℝ := ∑ i, ∫ z, K.seg C i (fun z' => H (N.c i z) (N.c i z')) z*C.D i z

variable (N) in
/-- Continuous functions of two points, invariant under the group. -/
structure Inv (H : X → X → ℝ) : Prop where
  cont : ∀ i, ContinuousOn (fun p : W × W => H (N.c i p.1) (N.c i p.2)) (ball 0 4 ×ˢ ball 0 4)
  inv : ∀ (g : Γ) x y, H (g • x) (g • y) = H x y

variable {H H' : X → X → ℝ}

omit [MeasurableSpace W] [BorelSpace W] in
theorem two_cont (hH : Inv N H) (i : N.ι) : Continuous fun p : W × W => K.F i p.1 p.2*(H (N.c i p.1) (N.c i p.2)*(C.D i p.1*C.D i p.2)) := by
  refine glue (S := closedBall 0 3 ×ˢ closedBall 0 3) (isClosed_closedBall.prod isClosed_closedBall) (isOpen_ball.prod isOpen_ball)
    (prod_mono three_sub three_sub) (K.cont i) (fun p hp => ?_) ((hH.cont i).mul (.mul ?_ ?_))
  · rw [mem_prod, not_and_or] at hp
    exact hp.elim (K.off i _ _) (K.off' i _ _)
  · exact (C.sD i).continuousOn.comp continuous_fst.continuousOn fun _ h => h.1
  · exact (C.sD i).continuousOn.comp continuous_snd.continuousOn fun _ h => h.2

theorem two_int (hH : Inv N H) (i : N.ι) :
    Integrable (fun p : W × W => K.F i p.1 p.2*(H (N.c i p.1) (N.c i p.2)*(C.D i p.1*C.D i p.2))) (volume.prod volume) := by
  refine (two_cont K C hH i).integrable_of_hasCompactSupport
    (HasCompactSupport.intro ((isCompact_closedBall (0 : W) 3).prod (isCompact_closedBall (0 : W) 3)) fun p hp => ?_)
  rw [mem_prod, not_and_or] at hp
  rw [hp.elim (K.off i _ _) (K.off' i _ _), zero_mul]

theorem Ker.J_eq (hH : Inv N H) : K.J C H = ∑ i, ∫ p : W × W, K.F i p.1 p.2*(H (N.c i p.1) (N.c i p.2)*(C.D i p.1*C.D i p.2))
    ∂(volume.prod volume) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_prod _ (two_int K C hH i)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  beta_reduce
  rw [Ker.seg, ← integral_mul_const]
  exact integral_congr_ae (.of_forall fun z' => by ring)

/-- The two points may be exchanged. -/
theorem Ker.J_symm (hH : Inv N H) (hH' : Inv N fun x y => H y x) : K.J C (fun x y => H y x) = K.J C H := by
  rw [K.J_eq C hH, K.J_eq C hH']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_prod_swap]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap, K.symm i p.2 p.1]
  ring

theorem Ker.J_add (hH : Inv N H) (hH' : Inv N H') (h : Inv N fun x y => H x y+H' x y) :
    K.J C (fun x y => H x y+H' x y) = K.J C H+K.J C H' := by
  rw [K.J_eq C hH, K.J_eq C hH', K.J_eq C h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_add (two_int K C hH i) (two_int K C hH' i)]
  exact integral_congr_ae (.of_forall fun p => by ring)

/-- A lower bound for the integral over the pairs of points. -/
theorem Ker.J_ge (hH : Inv N H) (h0 : ∀ x y, 0 ≤ H x y) (i : N.ι) {S : Set (W × W)} (mS : MeasurableSet S)
    (hS : S ⊆ closedBall 0 3 ×ˢ closedBall 0 3) {a : ℝ} (a0 : 0 ≤ a) (h : ∀ p ∈ S, a ≤ K.F i p.1 p.2*(C.D i p.1*C.D i p.2)) :
    ∫ p in S, a*H (N.c i p.1) (N.c i p.2) ∂(volume.prod volume) ≤ K.J C H := by
  have pos (j : N.ι) (p : W × W) : 0 ≤ K.F j p.1 p.2*(H (N.c j p.1) (N.c j p.2)*(C.D j p.1*C.D j p.2)) := by
    by_cases h1 : p.1 ∈ closedBall (0 : W) 3
    · by_cases h2 : p.2 ∈ closedBall (0 : W) 3
      · exact mul_nonneg (K.nonneg _ _ _) (mul_nonneg (h0 _ _)
          (mul_nonneg (C.pos j _ (three_sub h1)).le (C.pos j _ (three_sub h2)).le))
      · rw [K.off' j _ _ h2, zero_mul]
    · rw [K.off j _ _ h1, zero_mul]
  rw [K.J_eq C hH]
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => integral_nonneg (pos j)) (Finset.mem_univ i))
  refine le_trans ?_ (setIntegral_le_integral (s := S) (two_int K C hH i) (.of_forall (pos i)))
  have cH : ContinuousOn (fun p : W × W => a*H (N.c i p.1) (N.c i p.2)) (closedBall 0 3 ×ˢ closedBall 0 3) :=
    continuousOn_const.mul ((hH.cont i).mono (prod_mono three_sub three_sub))
  refine setIntegral_mono_on ((cH.integrableOn_compact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).mono_set hS)
    (two_int K C hH i).integrableOn mS fun p hp => ?_
  have := mul_le_mul_of_nonneg_right (h p hp) (h0 (N.c i p.1) (N.c i p.2))
  linarith

/-- An upper bound for the integral over the pairs of points. -/
theorem Ker.J_le (hH : Inv N H) {a V : ℝ} (h : ∀ i, ∀ z ∈ closedBall (0 : W) 3, K.seg C i (fun z' => H (N.c i z) (N.c i z')) z ≤ a)
    (hV : ∑ i, ∫ z in closedBall (0 : W) 3, C.D i z = V) : K.J C H ≤ a*V := by
  rw [← hV, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : W) 3) fun z hz => by
    rw [K.seg_off C i _ hz, zero_mul]]
  have i₁ : Integrable fun z => K.seg C i (fun z' => H (N.c i z) (N.c i z')) z*C.D i z := by
    refine (two_int K C hH i).integral_prod_left.congr (.of_forall fun z => ?_)
    beta_reduce
    rw [Ker.seg, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun z' => by ring)
  refine setIntegral_mono_on i₁.integrableOn ?_ measurableSet_closedBall fun z hz =>
    mul_le_mul_of_nonneg_right (h i z hz) (C.pos i z (three_sub hz)).le
  exact (continuousOn_const.mul ((C.sD i).continuousOn.mono three_sub)).integrableOn_compact (isCompact_closedBall _ _)
end HarmonicMaps
