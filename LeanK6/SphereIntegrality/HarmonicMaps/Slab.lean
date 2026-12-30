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

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Functions supported in thin slabs

A nonnegative function `g` with a mean value inequality, whose support is
covered by finitely many zero sets, vanishes at the origin if two zeros on a
line in the direction `e` are close to each other on the scale of the values
of `g` (`thin_zero`). The slopes of the summands `v a` of `g` in the
direction `e` are kept small on all scales by the mean value inequalities. -/
noncomputable section
namespace HarmonicMaps
open MeasureTheory Set Metric Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A set in a ball without far pairs in the direction `e` has small volume. -/
theorem slab (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E} (mS : MeasurableSet S) {x e : E} {R : ℝ}
    (hR : 0 < R) (sub : S ⊆ closedBall x R) (he : ‖e‖ = 1) {J : ℕ} (hJ : 0 < J)
    (sep : ∀ z s, z ∈ S → z+s • e ∈ S → 0 < s → s < R/J) :
    J*μ.real S ≤ 2^finrank ℝ E*μ.real (closedBall x R) := by
  have J0 : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  let T : ℝ := R/J
  have T0 : 0 < T := div_pos hR J0
  let F (j : Fin J) : Set E := (fun z => ((j : ℕ)*T) • e+z) '' S
  have mF (j) : MeasurableSet (F j) := (measurableEmbedding_addLeft _).measurableSet_image.mpr mS
  have vF (j) : μ (F j) = μ S := by
    simp only [F, image_add_left, measure_preimage_add]
  have key : ∀ i j : Fin J, (i : ℕ) < j → Disjoint (F i) (F j) := fun i j lt => by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
    have e₁ : z'+((((j : ℕ) : ℝ)-((i : ℕ) : ℝ))*T) • e = z := by
      have : ((j : ℕ)*T) • e+z' = ((i : ℕ)*T) • e+z := h
      rw [sub_mul, sub_smul, ← add_right_inj (((i : ℕ)*T) • e), ← this]
      abel
    have lt' : (1 : ℝ) ≤ ((j : ℕ) : ℝ)-((i : ℕ) : ℝ) := by
      have : ((i : ℕ) : ℝ)+1 ≤ (j : ℕ) := by exact_mod_cast lt
      linarith
    have : (((j : ℕ) : ℝ)-((i : ℕ) : ℝ))*T < T := sep z' _ hz' (e₁.symm ▸ hz) (by positivity)
    exact absurd this (not_lt.mpr (le_mul_of_one_le_left T0.le lt'))
  have dis : Pairwise (Function.onFun Disjoint F) := fun i j ne => by
    rcases lt_or_gt_of_ne (fun h : (i : ℕ) = j => ne (Fin.ext h)) with h | h
    · exact key i j h
    · exact (key j i h).symm
  have big : (⋃ j, F j) ⊆ closedBall x (2*R) := by
    refine iUnion_subset fun j => ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz' := mem_closedBall_iff_norm.mp (sub hz)
    rw [mem_closedBall_iff_norm]
    have : ‖((j : ℕ)*T) • e‖ ≤ R := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
      calc ((j : ℕ) : ℝ)*T ≤ J*T := mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt.le) T0.le
        _ = R := mul_div_cancel₀ _ J0.ne'
    calc ‖((j : ℕ)*T) • e+z-x‖ = ‖((j : ℕ)*T) • e+(z-x)‖ := by rw [add_sub_assoc]
      _ ≤ _ := norm_add_le _ _
      _ ≤ 2*R := by linarith
  have fin : μ (closedBall x (2*R)) ≠ ⊤ := measure_closedBall_lt_top.ne
  have tot : (J : ENNReal)*μ S ≤ μ (closedBall x (2*R)) := by
    calc (J : ENNReal)*μ S = ∑ j, μ (F j) := by simp [vF]
      _ = μ (⋃ j, F j) := by rw [measure_iUnion dis mF, tsum_fintype]
      _ ≤ _ := measure_mono big
  have := ENNReal.toReal_mono fin tot
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
  refine this.trans (le_of_eq ?_)
  change μ.real _ = _
  rw [Measure.real, Measure.real, Measure.addHaar_closedBall _ _ (by positivity),
    Measure.addHaar_closedBall _ _ hR.le, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), mul_pow]
  ring

/-- An averaging kernel. -/
structure Kernel (μ : Measure E) (L : ℝ) (ρ : E → ℝ) : Prop where
  cont : Continuous ρ
  nonneg : ∀ y, 0 ≤ ρ y
  supp : ∀ y, 1 < ‖y‖ → ρ y = 0
  one : ∫ y, ρ y ∂μ = 1
  shift : ∀ h, ∫ y, |ρ (y-h)-ρ y| ∂μ ≤ L*‖h‖

variable {μ : Measure E} [μ.IsAddHaarMeasure] {L : ℝ} {ρ : E → ℝ}

/-- The average of a function at the scale `t`. -/
def mean (μ : Measure E) (ρ : E → ℝ) (t : ℝ) (v : E → ℝ) (x : E) : ℝ := ∫ y, v (x+t • y)*ρ y ∂μ

namespace Kernel
variable (k : Kernel μ L ρ)
include k

theorem compact : HasCompactSupport ρ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) fun y hy => k.supp y (by simpa using hy)

theorem integrable {v : E → ℝ} (hv : Continuous v) (x : E) (t : ℝ) :
    Integrable (fun y => v (x+t • y)*ρ y) μ :=
  ((hv.comp (by fun_prop)).mul k.cont).integrable_of_hasCompactSupport k.compact.mul_left

theorem mean_le {v : E → ℝ} (hv : Continuous v) {x : E} {t c : ℝ} (h : ∀ y, ‖y‖ ≤ 1 → v (x+t • y) ≤ c) :
    mean μ ρ t v x ≤ c := by
  have : ∫ y, c*ρ y ∂μ = c := by rw [integral_const_mul, k.one, mul_one]
  rw [← this]
  refine integral_mono (k.integrable hv x t)
    ((k.cont.integrable_of_hasCompactSupport k.compact).const_mul c) fun y => ?_
  by_cases hy : ‖y‖ ≤ 1
  · exact mul_le_mul_of_nonneg_right (h y hy) (k.nonneg y)
  · simp [k.supp y (not_le.mp hy)]

theorem mean_abs {v : E → ℝ} (hv : Continuous v) {x : E} {t c : ℝ}
    (h : ∀ y, ‖y‖ ≤ 1 → |v (x+t • y)| ≤ c) : |mean μ ρ t v x| ≤ c := by
  refine abs_le.mpr ⟨?_, k.mean_le hv fun y hy => (abs_le.mp (h y hy)).2⟩
  have := k.mean_le (v := fun y => -v y) hv.neg (x := x) (t := t) (c := c)
    fun y hy => by have := (abs_le.mp (h y hy)).1; linarith
  have e : mean μ ρ t (fun y => -v y) x = -mean μ ρ t v x := by
    simp only [mean, neg_mul, integral_neg]
  linarith

theorem mean_sub {v w : E → ℝ} (hv : Continuous v) (hw : Continuous w) (t : ℝ) (x : E) :
    mean μ ρ t (fun y => v y-w y) x = mean μ ρ t v x-mean μ ρ t w x := by
  simp only [mean, sub_mul]
  exact integral_sub (k.integrable hv x t) (k.integrable hw x t)

/-- A small displacement changes the average of a bounded function little. -/
theorem mean_shift {v : E → ℝ} (hv : Continuous v) {x h : E} {t c : ℝ} (ht : 0 < t) (c0 : 0 ≤ c)
    (hc : ∀ z, ‖z-x‖ ≤ ‖h‖+t → |v z| ≤ c) : |mean μ ρ t v (x+h)-mean μ ρ t v x| ≤ c*(L*(‖h‖/t)) := by
  have e : mean μ ρ t v (x+h) = ∫ y, v (x+t • y)*ρ (y-t⁻¹ • h) ∂μ := by
    rw [mean, ← MeasureTheory.integral_sub_right_eq_self _ (t⁻¹ • h)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [smul_sub, smul_inv_smul₀ ht.ne']
    congr 2; abel
  have sh : Continuous fun y => ρ (y-t⁻¹ • h) := k.cont.comp (by fun_prop)
  have csh : HasCompactSupport fun y => ρ (y-t⁻¹ • h) := by
    have := k.compact.comp_homeomorph (Homeomorph.addRight (-(t⁻¹ • h)))
    simpa only [Function.comp_def, Homeomorph.coe_addRight, ← sub_eq_add_neg] using this
  have hv' : Continuous fun y => v (x+t • y) := hv.comp (by fun_prop)
  have i₁ : Integrable (fun y => v (x+t • y)*ρ (y-t⁻¹ • h)) μ :=
    (hv'.mul sh).integrable_of_hasCompactSupport csh.mul_left
  have id : Integrable (fun y => |ρ (y-t⁻¹ • h)-ρ y|) μ :=
    ((sh.integrable_of_hasCompactSupport csh).sub (k.cont.integrable_of_hasCompactSupport k.compact)).abs
  rw [e, mean, ← integral_sub i₁ (k.integrable hv x t)]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ y, |v (x+t • y)*ρ (y-t⁻¹ • h)-v (x+t • y)*ρ y| ∂μ ≤ ∫ y, c*|ρ (y-t⁻¹ • h)-ρ y| ∂μ := by
        refine integral_mono (i₁.sub (k.integrable hv x t)).abs (id.const_mul c) fun y => ?_
        simp only [← mul_sub, abs_mul]
        by_cases hy : ‖y‖ ≤ ‖h‖/t+1
        · refine mul_le_mul_of_nonneg_right (hc _ ?_) (abs_nonneg _)
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
          calc t*‖y‖ ≤ t*(‖h‖/t+1) := mul_le_mul_of_nonneg_left hy ht.le
            _ = _ := by field_simp
        · rw [not_le] at hy
          have n : ‖t⁻¹ • h‖ = ‖h‖/t := by
            rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_eq_div]
          have a := norm_sub_norm_le y (t⁻¹ • h)
          have p : 0 ≤ ‖h‖/t := by positivity
          rw [k.supp y (by linarith), k.supp _ (by linarith), sub_zero, abs_zero, mul_zero, mul_zero]
    _ = c*∫ y, |ρ (y-t⁻¹ • h)-ρ y| ∂μ := integral_const_mul _ _
    _ ≤ c*(L*‖t⁻¹ • h‖) := mul_le_mul_of_nonneg_left (k.shift _) c0
    _ = _ := by rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_eq_div]
/-- A small change of the kernel changes the average of a function with small
oscillation little. -/
theorem mean_vary {ρ' : E → ℝ} (k' : Kernel μ L ρ') {v : E → ℝ} (hv : Continuous v) {x : E} {t a c ε : ℝ}
    (c0 : 0 ≤ c) (hc : ∀ y, ‖y‖ ≤ 1 → |v (x+t • y)-a| ≤ c) (hε : ∫ y, |ρ' y-ρ y| ∂μ ≤ ε) :
    |mean μ ρ' t v x-mean μ ρ t v x| ≤ c*ε := by
  have i₀ := k.cont.integrable_of_hasCompactSupport (μ := μ) k.compact
  have i₁ := k'.cont.integrable_of_hasCompactSupport (μ := μ) k'.compact
  have e : mean μ ρ' t v x-mean μ ρ t v x = ∫ y, (v (x+t • y)-a)*(ρ' y-ρ y) ∂μ := by
    have h : ∀ y, (v (x+t • y)-a)*(ρ' y-ρ y) = (v (x+t • y)*ρ' y-v (x+t • y)*ρ y)-(a*ρ' y-a*ρ y) := fun y => by ring
    have a₁ : ∫ y, (v (x+t • y)*ρ' y-v (x+t • y)*ρ y) ∂μ = mean μ ρ' t v x-mean μ ρ t v x :=
      integral_sub (k'.integrable hv x t) (k.integrable hv x t)
    have a₂ : ∫ y, (a*ρ' y-a*ρ y) ∂μ = 0 := by
      rw [integral_sub (i₁.const_mul a) (i₀.const_mul a), integral_const_mul, integral_const_mul, k.one, k'.one,
        sub_self]
    have a₃ : Integrable (fun y => v (x+t • y)*ρ' y-v (x+t • y)*ρ y) μ :=
      (k'.integrable hv x t).sub (k.integrable hv x t)
    have a₄ : Integrable (fun y => a*ρ' y-a*ρ y) μ := (i₁.const_mul a).sub (i₀.const_mul a)
    simp only [h]
    rw [integral_sub a₃ a₄, a₁, a₂, sub_zero]
  rw [e]
  refine (abs_integral_le_integral_abs).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hε c0))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun y => abs_nonneg _) ((i₁.sub i₀).abs.const_mul c)
    (.of_forall fun y => ?_)
  simp only [abs_mul]
  by_cases hy : ‖y‖ ≤ 1
  · exact mul_le_mul_of_nonneg_right (hc y hy) (abs_nonneg _)
  · rw [k.supp y (not_le.mp hy), k'.supp y (not_le.mp hy), sub_zero, abs_zero, mul_zero, mul_zero]
end Kernel

/-- The averages with a kernel which depends on the centre. -/
theorem mean_family {ρ : E → E → ℝ} (cρ : Continuous fun p : E × E => ρ p.1 p.2) (k : ∀ x, Kernel μ L (ρ x))
    {v : E → ℝ} (hv : Continuous v) (t : ℝ) : Continuous fun x => mean μ (ρ x) t v x := by
  refine continuous_parametric_integral_of_continuous (f := fun x y => v (x+t • y)*ρ x y) (μ := μ)
    (s := closedBall 0 1) ?_ (isCompact_closedBall 0 1) |>.congr fun x => ?_
  · exact (hv.comp (by fun_prop)).mul cρ
  · refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    rw [(k x).supp y (by simpa using hy), mul_zero]

section Engine
variable {ι P : Type*} [Fintype ι] [Fintype P]

/-- The summands of a small function with mean value inequalities are close to
their averages. -/
theorem Kernel.near_mean (k : Kernel μ L ρ) {v : ι → E → ℝ} {g : E → ℝ} (hv : ∀ a, Continuous (v a))
    {x : E} {t c d : ℝ} (d0 : 0 ≤ d) (sum : ∀ z, ‖z-x‖ ≤ t → g z = ∑ a, v a z) (t0 : 0 < t) (g0 : 0 ≤ g x)
    (gc : ∀ z, ‖z-x‖ ≤ t → g z ≤ c) (mv : ∀ a, v a x ≤ mean μ ρ t (v a) x+d) (a : ι) :
    |v a x-mean μ ρ t (v a) x| ≤ c+Fintype.card ι*d := by
  classical
  have pt (y : E) (hy : ‖y‖ ≤ 1) : ‖x+t • y-x‖ ≤ t := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t0.le]
    exact mul_le_of_le_one_right t0.le hy
  have cont : Continuous fun z => ∑ a, v a z := by fun_prop
  have tot : ∑ b, mean μ ρ t (v b) x ≤ c := by
    have : mean μ ρ t (fun z => ∑ a, v a z) x = ∑ b, mean μ ρ t (v b) x := by
      simp only [mean, Finset.sum_mul]
      exact integral_finsetSum _ fun a _ => k.integrable (hv a) x t
    rw [← this]
    exact k.mean_le cont fun y hy => by rw [← sum _ (pt y hy)]; exact gc _ (pt y hy)
  have gx := sum x (by simpa using t0.le)
  have card : (1 : ℝ) ≤ Fintype.card ι := by
    have : Nonempty ι := ⟨a⟩
    exact_mod_cast Fintype.card_pos
  have c0 : 0 ≤ c := g0.trans (gc x (by simpa using t0.le))
  refine abs_le.mpr ⟨?_, by nlinarith [mv a]⟩
  have s₁ := Finset.add_sum_erase Finset.univ (fun b => v b x) (Finset.mem_univ a)
  have s₂ := Finset.add_sum_erase Finset.univ (fun b => mean μ ρ t (v b) x) (Finset.mem_univ a)
  have s₃ : ∑ b ∈ Finset.univ.erase a, v b x ≤
      ∑ b ∈ Finset.univ.erase a, mean μ ρ t (v b) x+Fintype.card ι*d := by
    refine (Finset.sum_le_sum fun b _ => mv b).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact Finset.card_le_univ _
  linarith

set_option maxHeartbeats 400000 in
theorem thin_zero (μ : Measure E) [μ.IsAddHaarMeasure] {e : E} (he : ‖e‖ = 1) {L C B κ : ℝ} (L0 : 0 ≤ L)
    (C0 : 0 ≤ C) (B0 : 0 ≤ B) (κ0 : 0 < κ) : ∃ δ : ℝ, 0 < δ ∧ ∀ (ρ : E → E → ℝ) (_ : ∀ x, Kernel μ L (ρ x)) (v : ι → E → ℝ)
      (g : E → ℝ) (f : P → E → ℝ), (Continuous fun p : E × E => ρ p.1 p.2) →
      (∀ x x' : E, ‖x‖ ≤ 1 → ‖x'‖ ≤ 1 → ∫ y, |ρ x' y-ρ x y| ∂μ ≤ δ*‖x'-x‖) → (∀ a, Continuous (v a)) → Continuous g → (∀ p, Continuous (f p)) →
      (∀ x, ‖x‖ ≤ 1 → g x = ∑ a, v a x) → (∀ x, ‖x‖ ≤ 1 → 0 ≤ g x) → (∀ x, ‖x‖ ≤ 1 → g x ≤ δ) →
      (∀ a x, ‖x‖ ≤ 1 → |v a x| ≤ δ) →
      (∀ a (x y : E), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → |v a y-v a x| ≤ B*‖y-x‖) →
      (∀ a (x : E) t, 0 < t → ‖x‖+t ≤ 1 → v a x ≤ mean μ (ρ x) t (v a) x+δ*t^2) →
      (∀ x t, 0 < t → ‖x‖+t ≤ 1 → g x*μ.real (closedBall x t) ≤
        C*∫ y in closedBall x t, g y ∂μ+δ*t^2*μ.real (closedBall x t)) →
      (∀ x, ‖x‖ ≤ 1 → g x ≠ 0 → ∃ p, f p x = 0) →
      (∀ p x s h, 0 < s → ‖x‖ ≤ 1 → ‖x+s • e‖ ≤ 1 → f p x = 0 → f p (x+s • e) = 0 → g x ≤ h →
        g (x+s • e) ≤ h → (∀ a, |v a (x+s • e)-v a x| ≤ κ*s+h) → κ*s < h) → g 0 = 0 := by
  let n : ℝ := Fintype.card ι
  let M : ℝ := Fintype.card P
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have M0 : 0 ≤ M := Nat.cast_nonneg _
  obtain ⟨J₀, hJ₀⟩ := exists_nat_ge (8*C*M*2^finrank ℝ E)
  let J := J₀+1
  have J0 : (0 : ℝ) < J := Nat.cast_pos.mpr J₀.succ_pos
  have hJ : 8*C*M*2^finrank ℝ E ≤ J := hJ₀.trans (by exact_mod_cast J₀.le_succ)
  let L₁ : ℝ := L+1
  have L₁0 : 0 ≤ L₁ := by positivity
  let D : ℝ := κ/(40*L₁+32*J)
  have den : 0 < 40*L₁+32*(J : ℝ) := by positivity
  have D0 : 0 < D := div_pos κ0 den
  have hD : D*(40*L₁+32*J) = κ := div_mul_cancel₀ _ den.ne'
  have DL : 40*D*L₁ ≤ κ := by nlinarith [mul_pos D0 J0]
  have DJ : 32*D*J ≤ κ := by nlinarith [mul_nonneg D0.le L₁0]
  refine ⟨D/(1+n+B), by positivity, ?_⟩
  set δ := D/(1+n+B) with δd
  have δ0 : 0 < δ := by positivity
  have δs : δ+n*δ+B*δ = D := by rw [δd]; field_simp
  have Bδ0 : 0 ≤ B*δ := mul_nonneg B0 δ0.le
  have δn : δ+n*δ ≤ D := by linarith
  have Bδ : B*δ ≤ D := by nlinarith [mul_nonneg n0 δ0.le]
  have δD : δ ≤ D := by nlinarith [mul_nonneg n0 δ0.le]
  intro ρ k v g f cρ vary cv cg cf sum pos small vs lip mv sub cover inc
  let q (j : ℕ) : ℝ := (1/2)^j
  have q0 (j) : 0 < q j := by positivity
  have q1 (j) : q j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have qs (j) : q (j+1) = q j/2 := by simp only [q, pow_succ]; ring
  -- the two statements on the ball of radius `q j`
  have main : ∀ j, (∀ x, ‖x‖ ≤ q j → g x ≤ δ*q j^2) ∧ ∀ a x s, 0 ≤ s → ‖x‖+s ≤ 3*q j/4 →
      |mean μ (ρ (x+s • e)) (q j/8) (v a) (x+s • e)-mean μ (ρ x) (q j/8) (v a) x| ≤
        D*L₁*(40-32*q j)*s := by
    -- the change of the kernel
    have turn (a : ι) (x : E) (s t : ℝ) (s0 : 0 ≤ s) (t0 : 0 < t) (h : ‖x‖+s+t ≤ 1) :
        |mean μ (ρ (x+s • e)) t (v a) (x+s • e)-mean μ (ρ x) t (v a) (x+s • e)| ≤ D*t*s := by
      have ns : ‖s • e‖ = s := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg s0]
      have nx : ‖x+s • e‖ ≤ ‖x‖+s := (norm_add_le _ _).trans_eq (by rw [ns])
      refine ((k x).mean_vary (k (x+s • e)) (cv a) (a := v a (x+s • e)) (c := B*t) (by positivity)
        (fun y hy => ?_) (vary x (x+s • e) (by linarith) (by linarith))).trans ?_
      · have ny : ‖t • y‖ ≤ t := by
          rw [norm_smul, Real.norm_of_nonneg t0.le]; exact mul_le_of_le_one_right t0.le hy
        refine (lip a _ _ (by linarith) ((norm_add_le _ _).trans (by linarith))).trans ?_
        rw [add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left ny B0
      · rw [add_sub_cancel_left, ns]
        have := mul_le_mul_of_nonneg_right Bδ (mul_nonneg t0.le s0)
        linarith
    intro j
    induction j with
    | zero =>
      have z : q 0 = 1 := pow_zero _
      rw [z]
      refine ⟨fun x hx => by simpa using small x hx, fun a x s s0 hs => ?_⟩
      have ns : ‖s • e‖ = s := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg s0]
      have p₁ := (k x).mean_shift (cv a) (x := x) (h := s • e) (t := 1/8) (c := δ) (by norm_num) δ0.le fun y hy =>
        vs a y (by
          have := norm_le_norm_add_norm_sub' y x
          rw [ns] at hy
          linarith)
      have p₂ := turn a x s (1/8) s0 (by norm_num) (by linarith)
      rw [ns] at p₁
      have := mul_le_mul_of_nonneg_right δD (mul_nonneg L0 s0)
      have := mul_nonneg D0.le s0
      have e : D*L₁*(40-32*1)*s = 8*(D*(L*s))+8*(D*s) := by simp only [L₁]; ring
      rw [e]
      rw [abs_le] at p₁ p₂ ⊢
      constructor <;> linarith [p₁.1, p₁.2, p₂.1, p₂.2]
    | succ j ih =>
      obtain ⟨G, Q⟩ := ih
      have qp := q0 j
      have p1 := q1 j
      have near (a : ι) (z : E) (hz : ‖z‖+q j/8 ≤ q j) :
          |v a z-mean μ (ρ z) (q j/8) (v a) z| ≤ D*q j^2 := by
        have h₁ (y : E) (hy : ‖y-z‖ ≤ q j/8) : ‖y‖ ≤ q j := by
          have := norm_le_norm_add_norm_sub' y z
          linarith
        have h₂ := (k z).near_mean (g := g) cv (x := z) (t := q j/8) (c := δ*q j^2) (d := δ*(q j/8)^2)
          (by positivity) (fun y hy => sum y ((h₁ y hy).trans p1)) (by linarith)
          (pos z (by linarith)) (fun y hy => G y (h₁ y hy))
          (fun a => mv a z _ (by linarith) (by linarith)) a
        refine h₂.trans ?_
        change _+n*_ ≤ _
        nlinarith [mul_nonneg (mul_nonneg n0 δ0.le) (sq_nonneg (q j)),
          mul_le_mul_of_nonneg_right δn (sq_nonneg (q j))]
      constructor
      · -- the zero sets are thin
        intro x hx
        rw [qs] at hx ⊢
        let R := q j/16
        have R0 : 0 < R := by positivity
        have inB (z : E) (hz : z ∈ closedBall x R) : ‖z‖ ≤ 9*q j/16 := by
          have := norm_le_norm_add_norm_sub' z x
          have := mem_closedBall_iff_norm.mp hz
          simp only [R] at this
          linarith
        let S (p : P) : Set E := closedBall x R ∩ {z | f p z = 0}
        have mS (p) : MeasurableSet (S p) :=
          (isClosed_closedBall.inter (isClosed_eq (cf p) continuous_const)).measurableSet
        have vol (p) : J*μ.real (S p) ≤ 2^finrank ℝ E*μ.real (closedBall x R) := by
          refine slab μ (mS p) R0 inter_subset_left he J₀.succ_pos fun z s hz hz' s0 => ?_
          have ns : ‖s • e‖ = s := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg s0.le]
          have b₁ := inB z hz.1
          have b₂ := inB _ hz'.1
          have sR : s ≤ q j/8 := by
            have a₁ := mem_closedBall_iff_norm.mp hz.1
            have a₂ := mem_closedBall_iff_norm.mp hz'.1
            have de : s • e = (z+s • e-x)-(z-x) := by abel
            have := norm_sub_le (z+s • e-x) (z-x)
            rw [← de, ns] at this
            simp only [R] at a₁ a₂
            linarith
          have key := inc p z s (2*D*q j^2) s0 (by linarith) (by linarith) hz.2 hz'.2
            ((G z (by linarith)).trans (by nlinarith [sq_nonneg (q j)]))
            ((G _ (by linarith)).trans (by nlinarith [sq_nonneg (q j)])) fun a => by
              have n₁ := near a z (by linarith)
              have n₂ := near a (z+s • e) (by linarith)
              have n₃ := Q a z s s0.le (by linarith)
              have n₄ : D*L₁*(40-32*q j)*s ≤ κ*s := by
                refine mul_le_mul_of_nonneg_right ?_ s0.le
                nlinarith [mul_nonneg (mul_nonneg D0.le L₁0) qp.le]
              rw [abs_le] at n₁ n₂ n₃ ⊢
              constructor <;> linarith [n₁.1, n₁.2, n₂.1, n₂.2, n₃.1, n₃.2]
          rw [lt_div_iff₀ (Nat.cast_pos.mpr J₀.succ_pos)]
          change s*(J : ℝ) < R
          have h₁ : κ*(s*J) < 2*D*q j^2*J := by nlinarith
          have h₂ : 2*D*q j^2*J ≤ κ*R := by
            simp only [R]
            have : 2*D*q j^2*J = 32*D*J*(q j^2/16) := by ring
            rw [this]
            refine mul_le_mul DJ ?_ (by positivity) κ0.le
            nlinarith
          exact lt_of_mul_lt_mul_left (h₁.trans_le h₂) κ0.le
        have finB : μ (closedBall x R) ≠ ⊤ := measure_closedBall_lt_top.ne
        have int : ∫ y in closedBall x R, g y ∂μ ≤ ∑ p, δ*q j^2*μ.real (S p) := by
          have e₁ (p) : δ*q j^2*μ.real (S p) =
              ∫ y in closedBall x R, {z | f p z = 0}.indicator (fun _ => δ*q j^2) y ∂μ := by
            rw [setIntegral_indicator (isClosed_eq (cf p) continuous_const).measurableSet,
              setIntegral_const, smul_eq_mul, mul_comm]
          simp only [e₁]
          have ii (p) : IntegrableOn ({z | f p z = 0}.indicator fun _ => δ*q j^2) (closedBall x R) μ :=
            (integrableOn_const finB).indicator (isClosed_eq (cf p) continuous_const).measurableSet
          rw [← integral_finsetSum _ fun p _ => ii p]
          refine setIntegral_mono_on (cg.continuousOn.integrableOn_compact (isCompact_closedBall x R))
            (integrable_finsetSum _ fun p _ => ii p) measurableSet_closedBall fun y hy => ?_
          have hy' := inB y hy
          have nn (p : P) : (0 : ℝ) ≤ Set.indicator {z : E | f p z = 0} (fun _ => δ*q j^2) y :=
            Set.indicator_nonneg (f := fun _ : E => δ*q j^2) (fun _ _ => by positivity) y
          by_cases z : g y = 0
          · rw [z]; exact Finset.sum_nonneg fun p _ => nn p
          · obtain ⟨p, hp⟩ := cover y (by linarith) z
            refine (G y (by linarith)).trans ?_
            have l := Finset.single_le_sum (f := fun p => Set.indicator {z : E | f p z = 0} (fun _ => δ*q j^2) y)
              (fun p _ => nn p) (Finset.mem_univ p)
            have i : Set.indicator {z : E | f p z = 0} (fun _ => δ*q j^2) y = δ*q j^2 :=
              Set.indicator_of_mem hp _
            exact i.symm.le.trans l
        have mb : 0 < μ.real (closedBall x R) :=
          ENNReal.toReal_pos (measure_closedBall_pos μ x R0).ne' finB
        have s₁ := sub x R R0 (by simp only [R]; linarith)
        have s₂ : ∑ p, δ*q j^2*μ.real (S p) ≤
            M*(δ*q j^2*(2^finrank ℝ E*μ.real (closedBall x R)/J)) := by
          refine (Finset.sum_le_card_nsmul _ _ _ fun p _ => ?_).trans (le_of_eq (nsmul_eq_mul _ _))
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [le_div_iff₀ J0, mul_comm]
          exact vol p
        have s₃ : g x*μ.real (closedBall x R) ≤ δ*(q j/2)^2*μ.real (closedBall x R) := by
          refine (s₁.trans (add_le_add_left (mul_le_mul_of_nonneg_left (int.trans s₂) C0) _)).trans ?_
          have : C*(M*(δ*q j^2*(2^finrank ℝ E*μ.real (closedBall x R)/J))) =
              8*C*M*2^finrank ℝ E/J*(δ*q j^2/8*μ.real (closedBall x R)) := by ring
          rw [this]
          have h₁ : 8*C*M*2^finrank ℝ E/J*(δ*q j^2/8*μ.real (closedBall x R)) ≤ δ*q j^2/8*μ.real (closedBall x R) :=
            mul_le_of_le_one_left (by positivity) ((div_le_one J0).mpr hJ)
          have h₂ : 0 ≤ δ*q j^2*μ.real (closedBall x R) := by positivity
          have h₃ : δ*R^2*μ.real (closedBall x R) = δ*q j^2*μ.real (closedBall x R)/256 := by
            simp only [R]; ring
          have h₄ : δ*(q j/2)^2*μ.real (closedBall x R) = δ*q j^2*μ.real (closedBall x R)/4 := by ring
          have h₅ : δ*q j^2/8*μ.real (closedBall x R) = δ*q j^2*μ.real (closedBall x R)/8 := by ring
          rw [h₃, h₄]
          rw [h₅] at h₁ ⊢
          linarith
        exact le_of_mul_le_mul_right s₃ mb
      · -- the slopes on the smaller scale
        intro a x s s0 hs
        rw [qs] at hs ⊢
        have ns : ‖s • e‖ = s := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg s0]
        let A : E → ℝ := fun z => mean μ (ρ z) (q j/8) (v a) z
        have cA : Continuous A := mean_family cρ k (cv a) _
        let ρ₀ := ρ x
        have k₀ : Kernel μ L ρ₀ := k x
        let w : E → ℝ := fun z => v a z-A z
        have cw : Continuous w := (cv a).sub cA
        have t0 : 0 < q j/2/8 := by positivity
        have dec (z : E) : mean μ ρ₀ (q j/2/8) (v a) z = mean μ ρ₀ (q j/2/8) w z+mean μ ρ₀ (q j/2/8) A z := by
          have := k₀.mean_sub (cv a) cA (q j/2/8) z
          simp only [w]
          linarith
        have p₁ := k₀.mean_shift cw (x := x) (h := s • e) (t := q j/2/8) (c := D*q j^2) t0 (by positivity)
          fun z hz => by
            rw [ns] at hz
            have := norm_le_norm_add_norm_sub' z x
            exact near a z (by linarith)
        have cs : Continuous fun z => A (z+s • e) := cA.comp (by fun_prop)
        have p₂ : |mean μ ρ₀ (q j/2/8) (fun z => A (z+s • e)-A z) x| ≤ D*L₁*(40-32*q j)*s := by
          refine k₀.mean_abs (cs.sub cA) fun y hy => Q a _ s s0 ?_
          have : ‖x+(q j/2/8) • y‖ ≤ ‖x‖+q j/2/8 := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, Real.norm_of_nonneg t0.le]
            linarith [mul_le_of_le_one_right t0.le hy]
          linarith
        rw [k₀.mean_sub cs cA] at p₂
        have e₁ : mean μ ρ₀ (q j/2/8) (fun z => A (z+s • e)) x = mean μ ρ₀ (q j/2/8) A (x+s • e) := by
          simp only [mean]
          congr 1; funext y
          rw [add_right_comm]
        rw [e₁] at p₂
        have p₃ := turn a x s (q j/2/8) s0 t0 (by linarith)
        have e₂ : D*q j^2*(L*(‖s • e‖/(q j/2/8))) = 16*D*L*q j*s := by rw [ns]; field_simp; ring
        rw [e₂] at p₁
        have p₄ : |mean μ (ρ x) (q j/2/8) (v a) (x+s • e)-mean μ (ρ x) (q j/2/8) (v a) x| ≤
            16*D*L*q j*s+D*L₁*(40-32*q j)*s := by
          change |mean μ ρ₀ (q j/2/8) (v a) (x+s • e)-mean μ ρ₀ (q j/2/8) (v a) x| ≤ _
          rw [dec, dec, add_sub_add_comm]
          exact (abs_add_le _ _).trans (add_le_add p₁ p₂)
        have e₃ : D*L₁*(40-32*(q j/2))*s = D*L₁*(40-32*q j)*s+(16*D*L*q j*s+16*(D*q j*s)) := by
          simp only [L₁]; ring
        have : 0 ≤ D*q j*s := by positivity
        rw [e₃]
        refine (abs_sub_le _ (mean μ (ρ x) (q j/2/8) (v a) (x+s • e)) _).trans ((add_le_add p₃ p₄).trans ?_)
        linarith
  refine le_antisymm (le_of_forall_pos_le_add fun ε ε0 => ?_) (pos 0 (by simp))
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos ε0 δ0) (by norm_num : (1/2 : ℝ) < 1)
  have := (main j).1 0 (by simpa using (q0 j).le)
  have h₁ : q j < ε/δ := hj
  rw [lt_div_iff₀ δ0] at h₁
  nlinarith [mul_le_mul_of_nonneg_left (q1 j) (mul_nonneg δ0.le (q0 j).le)]
end Engine
end HarmonicMaps
