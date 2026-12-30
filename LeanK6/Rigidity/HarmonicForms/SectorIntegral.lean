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

public import LeanK6.Rigidity.HarmonicForms.BranchNull

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 4800

namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Metric Set Module
open scoped RealInnerProductSpace ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Rotations
open MeasureTheory

variable {Γ X W : Type} [Group Γ] [MulAction Γ X] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {c d : W → X} {D E : W → ℝ}
    (R : Rotations ℝ c 4) (S : Rotations ℝ d 4) (g : Γ)

variable [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

def summand (D k h : W → ℝ) (b : W) (j : S.G) (c : W → X) (y : W) :=
  k y * h (S.branch g c b j y) * D y

def term (D k h : W → ℝ) (a b : W) (i : R.G) (j : S.G) : W → ℝ :=
  (R.patch S g a b i j).indicator (S.summand g D k h b j c)

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem sum_term (k h : W → ℝ) (hk : ∀ y, y ∉ ball (0 : W) 4 → k y = 0)
    {a b y : W} (k₁ : y ∈ R.good a) (k₂ : y ∈ ball (0 : W) 4 →
      ∀ x ∈ ball (0 : W) 4, c y = g • d x → x ∈ S.good b) :
    k y * S.push h (g⁻¹ • c y) * D y = ∑ i, ∑ j, R.term S g D k h a b i j y := by
  by_cases e : ∃ x ∈ ball (0 : W) 4, c y = g • d x
  swap
  · have z : S.push h (g⁻¹ • c y) = 0 :=
      S.push_none _ fun x hx t => e ⟨x,hx,by rw [t,smul_inv_smul]⟩
    rw [z,mul_zero,zero_mul]
    symm
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      indicator_of_notMem (fun m => by
        obtain ⟨_,x,hx,f⟩ := (show y ∈ R.patch S g a b i j from m)
        exact e ⟨x,hx.2,f⟩) _
  by_cases hy : y ∈ ball (0 : W) 4
  swap
  · rw [hk _ hy,zero_mul,zero_mul]
    symm
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      indicator_of_notMem (fun m => hy (show y ∈ R.patch S g a b i j from m).1.2) _
  obtain ⟨x,hx,e⟩ := e
  have t := k₂ hy x hx e
  obtain ⟨i,hi⟩ := mem_iUnion.mp k₁
  rw [Finset.sum_eq_single i]
  · rw [e,inv_smul_smul,S.push_sum h hx t,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨z,hz,kz⟩ := S.select_exists j hx t
    have m : y ∈ R.patch S g a b i j := ⟨⟨hi,hy⟩,z,hz,by rw [kz,e]⟩
    rw [term,indicator_of_mem m,summand,branch,e,inv_smul_smul]
  · intro l _ ne
    exact Finset.sum_eq_zero fun j _ => indicator_of_notMem (fun m =>
      ne (R.chamber_unique (show y ∈ R.patch S g a b l j from m).1.1 hi)) _
  · simp

theorem term_integrable (l : Compatible c d g D E) {h k : W → ℝ} (hk : Continuous k)
    (hD : ContinuousOn D (ball 0 4)) (hh : Continuous h) (hb : HasCompactSupport h)
    (v : Integrable (fun y => k y * D y) volume)
    (a b : W) (i : R.G) (j : S.G) :
    Integrable (R.term S g D k h a b i j) volume := by
  let U := R.patch S g a b i j
  have o : IsOpen U := R.patch_open S g l a b i j
  rw [term,integrable_indicator_iff o.measurableSet]
  obtain ⟨T,t⟩ := hb.exists_bound_of_continuous hh
  have e : ContinuousOn (S.summand g D k h b j c) U := by
    intro y hy
    have hf := (R.branch_law S g l hy).2.1.continuousAt
    exact (hk.continuousAt.mul (hh.continuousAt.comp hf) |>.mul
      (hD.continuousAt (isOpen_ball.mem_nhds hy.1.2))).continuousWithinAt
  refine (v.norm.const_mul T).restrict.mono' (e.aestronglyMeasurable o.measurableSet) ?_
  filter_upwards with y
  rw [summand,mul_comm (k y),mul_assoc,norm_mul]
  exact mul_le_mul_of_nonneg_right (t _) (norm_nonneg _)

theorem term_integral (l : Compatible c d g D E) (l' : Compatible d c g⁻¹ E D)
    (k h : W → ℝ) (a b : W) (i : R.G) (j : S.G) :
    ∫ y, R.term S g D k h a b i j y = ∫ x, S.term R g⁻¹ E h k b a j i x := by
  have o := (R.patch_open S g l a b i j).measurableSet
  have o' := (S.patch_open R g⁻¹ l' b a j i).measurableSet
  unfold term
  rw [integral_indicator o,integral_indicator o',← R.branch_range S g a b i j,
    integral_image_eq_integral_abs_det_fderiv_smul volume o
      (fun y hy => (R.branch_law S g l hy).2.1.hasFDerivWithinAt) (R.branch_inj S g a b i j)]
  refine setIntegral_congr_fun o fun y hy => ?_
  rw [summand,summand,R.cancel S g hy,(R.branch_law S g l hy).2.2,smul_eq_mul]
  ring

end Rotations

namespace Rotations
open MeasureTheory

variable {Γ X W : Type} [Group Γ] [MulAction Γ X] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {c d : W → X} {D E : W → ℝ}
    (R : Rotations ℝ c 4) (S : Rotations ℝ d 4) (g : Γ)

variable [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

structure Weight (D k : W → ℝ) : Prop where
  cont : Continuous k
  density : ContinuousOn D (ball 0 4)
  compact : HasCompactSupport k
  support : ∀ x, x ∉ ball (0 : W) 4 → k x = 0
  integrable : Integrable (fun y => k y * D y) volume

variable {k h : W → ℝ} (l : Compatible c d g D E) (v : Compatible d c g⁻¹ E D)
    (u : Weight D k) (w : Weight E h)
include l v u w

theorem integral_sectors {a b : W} (ha : Function.Injective (R.score a))
    (hb : Function.Injective (S.score b)) :
    ∫ y, k y * S.push h (g⁻¹ • c y) * D y =
      ∑ i, ∑ j, ∫ y, R.term S g D k h a b i j y := by
  have eq : ∀ᵐ y, k y * S.push h (g⁻¹ • c y) * D y =
      ∑ i, ∑ j, R.term S g D k h a b i j y := by
    filter_upwards [R.good_ae ha,R.transmit g v (S.good_ae hb)] with y p q
    exact R.sum_term S g k h u.support p q
  have int (i : R.G) (j : S.G) := R.term_integrable S g l
    u.cont u.density w.cont w.compact u.integrable a b i j
  rw [integral_congr_ae eq,integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => int i j))]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => int i j)

include R in
theorem swap :
    ∫ y, k y * S.push h (g⁻¹ • c y) * D y =
      ∫ x, h x * R.push k (g • d x) * E x := by
  obtain ⟨a,ha⟩ := R.scores.exists
  obtain ⟨b,hb⟩ := S.scores.exists
  have right := S.integral_sectors R g⁻¹ v (by rw [inv_inv]; exact l) w u hb ha
  simp only [inv_inv] at right
  rw [R.integral_sectors S g l v u w ha hb,right,Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    R.term_integral S g l v k h a b i j

end Rotations

end LeanK6.PeriodMaps.Harmonic.Elliptic
end

