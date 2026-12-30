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

public import LeanK6.Rigidity.Cohomology.Sphere.MeromorphicRatio
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Meromorphic descent for a monic relation at the boundary (§4.6)

A common power clears every coefficient pole, including when some coefficients
vanish identically. The scaled root is bounded by a continuous function at zero,
so Riemann's theorem supplies an analytic extension of its punctured germ.
-/

open Filter
open scoped Topology

namespace LeanK6.MonicPolynomialGerms

/-- The largest of the individual pole-clearing exponents works for every coefficient. -/
private theorem common_power {n : ℕ} {a : Fin n → ℂ → ℂ}
    (ha : ∀ i, MeromorphicAt (a i) 0) :
    ∃ M : ℕ, ∀ i, AnalyticAt ℂ (fun z ↦ z ^ M * a i z) 0 := by
  have h : ∀ i, ∃ m : ℕ, AnalyticAt ℂ (fun z ↦ z ^ m * a i z) 0 := by
    intro i
    obtain ⟨m, hm⟩ := ha i
    exact ⟨m, by simpa only [sub_zero, smul_eq_mul] using hm⟩
  choose m hm using h
  let M := Finset.univ.sup m
  refine ⟨M, fun i ↦ ?_⟩
  have hi : m i ≤ M := Finset.le_sup (f := m) (Finset.mem_univ i)
  have hid : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
  simpa only [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi] using
    (hid.fun_pow (M - m i)).fun_mul (hm i)

/-- A scaled Cauchy bound. For a root outside the unit disk, divide the triangle
inequality for the relation multiplied by `c` by the positive factor `‖w‖ ^ (n - 1)`. -/
private theorem scaled_root_bound {n : ℕ} (hn : 0 < n) (c : ℂ) (b : Fin n → ℂ) (w : ℂ)
    (h : w ^ n + (∑ i : Fin n, b i * w ^ i.val) = 0) :
    ‖c * w‖ ≤ max ‖c‖ (∑ i : Fin n, ‖c * b i‖) := by
  rcases le_or_gt ‖w‖ 1 with hw | hw
  · apply le_max_of_le_left
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg c) hw
  apply le_max_of_le_right
  apply (mul_le_mul_iff_left₀ (pow_pos (zero_lt_one.trans hw) (n - 1))).mp
  calc
    ‖c * w‖ * ‖w‖ ^ (n - 1) = ‖c * w ^ n‖ := by
      rw [← norm_pow, ← norm_mul, mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
    _ = ‖∑ i : Fin n, c * b i * w ^ i.val‖ := by
      rw [add_eq_zero_iff_eq_neg.mp h, mul_neg, norm_neg, Finset.mul_sum]
      simp only [mul_assoc]
    _ ≤ ∑ i : Fin n, ‖c * b i * w ^ i.val‖ := norm_sum_le _ _
    _ ≤ (∑ i : Fin n, ‖c * b i‖) * ‖w‖ ^ (n - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hw.le (Nat.le_sub_one_of_lt i.isLt)) (norm_nonneg _)

/-- An analytic germ on a punctured neighbourhood of zero satisfying a monic
relation with meromorphic coefficients is meromorphic at zero. The relation
and the analyticity assumption impose no condition on `f 0`. -/
theorem meromorphicAt_of_monic {n : ℕ} (hn : 0 < n) {a : Fin n → ℂ → ℂ} {f : ℂ → ℂ}
    (ha : ∀ i, MeromorphicAt (a i) 0)
    (hf : ∀ᶠ z in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ f z)
    (hrel : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ^ n + (∑ i : Fin n, a i z * f z ^ i.val) = 0) :
    MeromorphicAt f 0 := by
  obtain ⟨M, hM⟩ := common_power ha
  let g : ℂ → ℂ := fun z ↦ z ^ M * f z
  have hp (z : ℂ) : AnalyticAt ℂ (fun t : ℂ ↦ t ^ M) z := analyticAt_id.fun_pow M
  have hg : ∀ᶠ z in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ g z :=
    hf.mono fun z hz ↦ (hp z).fun_mul hz
  have hsum : ContinuousAt (fun z : ℂ ↦ ∑ i : Fin n, ‖z ^ M * a i z‖) 0 :=
    tendsto_finsetSum _ fun i _ ↦ (hM i).continuousAt.norm
  obtain ⟨C, hC⟩ := ((hp 0).continuousAt.norm.tendsto.max hsum.tendsto).isBoundedUnder_le
  have hb : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖g z‖ ≤ C := by
    filter_upwards [hrel, (eventually_map.mp hC).filter_mono nhdsWithin_le_nhds] with z he hz
    exact (scaled_root_bound hn (z ^ M) (fun i ↦ a i z) (f z) he).trans hz
  obtain ⟨s, hs, hopen, hzero⟩ :=
    eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hg.and hb))
  have hd : DifferentiableOn ℂ g (s \ {0}) :=
    fun z hz ↦ (hs z hz.1 hz.2).1.differentiableAt.differentiableWithinAt
  have hb' : BddAbove (norm ∘ g '' (s \ {0})) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hs z hz.1 hz.2).2
  have h₀ := hopen.mem_nhds hzero
  have hu := (Complex.differentiableOn_update_limUnder_of_bddAbove h₀ hd hb').analyticAt h₀
  refine MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr ⟨-(M : ℤ), _, hu, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz₀ : z ≠ 0 := hz
  rw [sub_zero, smul_eq_mul, zpow_neg, zpow_natCast, Function.update_of_ne hz₀]
  exact (inv_mul_cancel_left₀ (pow_ne_zero M hz₀) (f z)).symm

end LeanK6.MonicPolynomialGerms
