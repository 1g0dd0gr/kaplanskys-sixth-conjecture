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

public import LeanK6.LinkInvariants.LinkGeometry.Extension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Geometry
open LinkApprox LinkLimit SphericalLinks Framing Regularization LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical ContDiff RealInnerProductSpace
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J : Type*} {l : Filter I} {k : Filter J}
    {C D B : Type} {S : Stereo} {L M : C1Link C E3}

open intervalIntegral
open MeasureTheory (volume)

def avg (f : ℝ → E3) (r t : ℝ) : E3 := ∫ x in (0:ℝ)..1, f (t + r*x)

variable {f : ℝ → E3}

theorem periodic_avg (p : Periodic f 1) (r : ℝ) : Periodic (avg f r) 1 := by
  intro t
  refine integral_congr fun x _ => ?_
  rw [add_right_comm,p]

theorem avg_deriv (h : Continuous f) (a : r ≠ 0) (t : ℝ) :
    HasDerivAt (avg f r) (r⁻¹ • (f (t+r) - f t)) t := by
  let g (t : ℝ) := ∫ x in (0:ℝ)..t, f x
  have d (s : ℝ) : HasDerivAt g (f s) s := integral_hasDerivAt_right
    (h.intervalIntegrable _ _) h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have v : avg f r = fun t => r⁻¹ • (g (t+r) - g t) := by
    funext s
    have e := integral_add_adjacent_intervals (h.intervalIntegrable (μ:=volume) 0 s)
      (h.intervalIntegrable s (s+r))
    rw [avg,integral_comp_add_mul f a,mul_zero,add_zero,mul_one]
    simp only [g,← e,add_sub_cancel_left]
  rw [v]
  have m : HasDerivAt (fun y => g (y+r)) (f (t+r)) t := by
    simpa only [mul_one,one_smul] using!
      (d (t+r)).scomp t ((hasDerivAt_id' t).add_const r)
  exact (m.fun_sub (d t)).const_smul r⁻¹

theorem avg_smooth (h : Continuous f) (a : r ≠ 0) : ContDiff ℝ 1 (avg f r) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (avg_deriv h a t).differentiableAt,?_⟩
  rw [show deriv (avg f r) = _ from funext fun t => (avg_deriv h a t).deriv]
  exact (continuous_const (y:=r⁻¹)).smul ((h.comp (continuous_id.add continuous_const)).sub h)

theorem converges_avg {F : I → ℝ → E3} {R : I → ℝ}
    (h : Converges l F f) (v : ∀ i, Continuous (F i)) (p : Tendsto R l (𝓝 0)) :
    Converges l (fun i => avg (F i) (R i)) f := by
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have u : ∀ᶠ i : I × ℝ in l ×ˢ 𝓝 t, ∀ s ∈ Icc (0:ℝ) 1,
      dist (F i.1 (i.2 + R i.1 * s)) (f t) < ε/2 := by
    apply compact_uniform isCompact_Icc
    intro s _
    have b : Tendsto (fun y : (I × ℝ) × ℝ => y.1.2 + R y.1.1 * y.2)
        ((l ×ˢ 𝓝 t) ×ˢ 𝓝 s) (𝓝 t) := by
      simpa only [zero_mul,add_zero] using!
        (tendsto_snd.comp tendsto_fst).add ((p.comp (tendsto_fst.comp tendsto_fst)).mul tendsto_snd)
    exact Metric.tendsto_nhds.mp (h.along (tendsto_fst.comp tendsto_fst) b) _ (half_pos he)
  filter_upwards [u] with y g
  let z (x : ℝ) := F y.1 (y.2 + R y.1 * x)
  have a : Continuous z := (v _).comp (continuous_const.add (continuous_const.mul continuous_id))
  have b : ‖∫ x in (0:ℝ)..1, z x - f t‖ ≤ ε/2 * |(1:ℝ)-0| := by
    apply norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le zero_le_one] at hx
    rw [← dist_eq_norm]
    exact (g x ⟨hx.1.le,hx.2⟩).le
  rw [integral_sub (a.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_const,sub_zero,abs_one,one_smul,mul_one] at b
  rw [dist_eq_norm]
  exact b.trans_lt (half_lt_self he)

theorem avg_zero (f : ℝ → E3) (t : ℝ) : avg f 0 t = f t := by
  simp only [avg,zero_mul,add_zero,intervalIntegral.integral_const,sub_zero,one_smul]

theorem continuous_avg [TopologicalSpace I] {F : I → ℝ → E3} {R : I → ℝ}
    (h : Continuous (uncurry F)) (p : Continuous R) :
    Continuous (fun i : I × ℝ => avg (F i.1) (R i.1) i.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun i : I × ℝ => fun t => F i.1 (i.2+R i.1*t))
  exact h.comp ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).add ((p.comp (continuous_fst.comp continuous_fst)).mul
      continuous_snd)))

end LeanK6.Divisibility.Geometry
end

