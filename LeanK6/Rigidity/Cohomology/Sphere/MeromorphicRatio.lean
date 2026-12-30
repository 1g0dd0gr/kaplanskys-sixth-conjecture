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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Tactic.Choose
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The local frame ratio in §4.6

The equality for a meromorphic function only holds off the centre. The analytic
factor and its map into the units are defined on the entire open disk.
-/

open Filter
open scoped Topology

namespace LeanK6.PeriodMaps.Sphere.Geo.Mark

/-- Strip off both the meromorphic power and any remaining analytic zero. -/
theorem exists_sphereLaurent_germ {f : ℂ → ℂ} (hf : MeromorphicAt f 0)
    (hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0) :
    ∃ (a : ℤ) (u : ℂ → ℂ), AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = z ^ a * u z := by
  obtain ⟨n, g, hg, hfg⟩ := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mp hf
  have hg₀ : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0 := by
    intro hzero
    obtain ⟨z, hz, he, hgzero⟩ :=
      (hne.and (hfg.and (hzero.filter_mono nhdsWithin_le_nhds))).exists
    exact hz (he.trans (by rw [hgzero, smul_zero]))
  obtain ⟨m, u, hu, hu₀, hgu⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hg₀
  refine ⟨n + (m : ℤ), u, hu, hu₀, ?_⟩
  filter_upwards [hfg, hgu.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with z hz hgz hz₀
  have h : z ≠ 0 := hz₀
  rw [hz, hgz, sub_zero, smul_eq_mul, smul_eq_mul, zpow_add₀ h, zpow_natCast, mul_assoc]

/-- The factor is analytic and nowhere zero on the full ball. Only the last
field excludes zero, so the value assigned to a meromorphic function there is free. -/
structure MeromorphicFrameRatio (f : ℂ → ℂ) (r : ℝ) (a : ℤ) (u : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ u (Metric.ball 0 r)
  nonzero : ∀ z ∈ Metric.ball (0 : ℂ) r, u z ≠ 0
  eq_mul : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → f z = z ^ a * u z

namespace MeromorphicFrameRatio

variable {f u : ℂ → ℂ} {r s : ℝ} {a : ℤ}

/-- Shrinking preserves the exponent and analytic factor. -/
theorem mono (h : MeromorphicFrameRatio f r a u) (hs : s ≤ r) : MeromorphicFrameRatio f s a u where
  analytic z hz := h.analytic z (Metric.ball_subset_ball hs hz)
  nonzero z hz := h.nonzero z (Metric.ball_subset_ball hs hz)
  eq_mul z hz := h.eq_mul z (Metric.ball_subset_ball hs hz)

/-- Bundle the restriction of the analytic factor, including its central value. -/
noncomputable def unit (h : MeromorphicFrameRatio f r a u) : C(Metric.ball (0 : ℂ) r, ℂˣ) where
  toFun z := Units.mk0 (u z) (h.nonzero z z.property)
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr
    (continuousOn_iff_continuous_restrict.mp h.analytic.continuousOn)

@[simp] theorem coe_unit (h : MeromorphicFrameRatio f r a u) (z : Metric.ball (0 : ℂ) r) :
    (h.unit z : ℂ) = u z := rfl

theorem eq_unit (h : MeromorphicFrameRatio f r a u) (z : Metric.ball (0 : ℂ) r)
    (hz : (z : ℂ) ≠ 0) : f z = (z : ℂ) ^ a * (h.unit z : ℂ) :=
  h.eq_mul z z.property hz

theorem ne_zero (h : MeromorphicFrameRatio f r a u) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r)
    (hz₀ : z ≠ 0) : f z ≠ 0 := by
  rw [h.eq_mul z hz hz₀]
  exact mul_ne_zero (zpow_ne_zero a hz₀) (h.nonzero z hz)

end MeromorphicFrameRatio

/-- A meromorphic germ nonzero on a punctured neighbourhood has a Laurent
factorization on a positive-radius disk, with a unit extending over zero. -/
theorem exists_sphereLaurent {f : ℂ → ℂ} (hf : MeromorphicAt f 0)
    (hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0) :
    ∃ (a : ℤ) (u : ℂ → ℂ) (r : ℝ), 0 < r ∧ AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      MeromorphicFrameRatio f r a u := by
  obtain ⟨a, u, hu, hu₀, he⟩ := exists_sphereLaurent_germ hf hne
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp
    (hu.eventually_analyticAt.and
      ((hu.continuousAt.eventually_ne hu₀).and (eventually_nhdsWithin_iff.mp he)))
  exact ⟨a, u, r, hr, hu, hu₀, fun z hz ↦ (h z hz).1, fun z hz ↦ (h z hz).2.1,
    fun z hz hz₀ ↦ (h z hz).2.2 hz₀⟩

/-- Explicit unbundled disk identities, with the same factor in both identities. -/
theorem exists_sphereLaurent_unit {f : ℂ → ℂ} (hf : MeromorphicAt f 0)
    (hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0) :
    ∃ (a : ℤ) (u : ℂ → ℂ) (r : ℝ), 0 < r ∧ AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → f z = z ^ a * u z) ∧
      ∃ U : C(Metric.ball (0 : ℂ) r, ℂˣ), (∀ z, (U z : ℂ) = u z) ∧
        ∀ z : Metric.ball (0 : ℂ) r, (z : ℂ) ≠ 0 → f z = (z : ℂ) ^ a * (U z : ℂ) := by
  obtain ⟨a, u, r, hr, hu, hu₀, h⟩ := exists_sphereLaurent hf hne
  exact ⟨a, u, r, hr, hu, hu₀, h.eq_mul, h.unit, h.coe_unit, h.eq_unit⟩

/-- A single bound works for every index and every smaller positive radius,
with the same powers and factors. The finite index type may be empty. -/
theorem exists_sphereLaurent_finite {ι : Type*} [Finite ι] {f : ι → ℂ → ℂ}
    (hf : ∀ i, MeromorphicAt (f i) 0)
    (hne : ∀ i, ∀ᶠ z in 𝓝[≠] (0 : ℂ), f i z ≠ 0) :
    ∃ (a : ι → ℤ) (u : ι → ℂ → ℂ) (R : ℝ), 0 < R ∧
      ∀ i, AnalyticAt ℂ (u i) 0 ∧ u i 0 ≠ 0 ∧
        ∀ r : ℝ, 0 < r → r ≤ R → MeromorphicFrameRatio (f i) r (a i) (u i) := by
  choose a u ρ h using fun i ↦ exists_sphereLaurent (hf i) (hne i)
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r < ρ i :=
    eventually_all.mpr fun i ↦ nhdsWithin_le_nhds (Iio_mem_nhds (h i).1)
  obtain ⟨R, hR, hlt⟩ := (eventually_mem_nhdsWithin.and hsmall).exists
  exact ⟨a, u, R, hR, fun i ↦ ⟨(h i).2.1, (h i).2.2.1,
    fun _ _ hr ↦ (h i).2.2.2.mono (hr.trans (hlt i).le)⟩⟩

/-- Analytic numerator and denominator may both vanish at zero. The hypotheses
exclude precisely the two identically zero germs. -/
theorem exists_sphereLaurent_div {g h : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) (hh : AnalyticAt ℂ h 0)
    (hg₀ : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0) (hh₀ : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), h z = 0) :
    ∃ (a : ℤ) (u : ℂ → ℂ) (r : ℝ), 0 < r ∧ AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      MeromorphicFrameRatio (fun z ↦ g z / h z) r a u := by
  apply exists_sphereLaurent (hg.meromorphicAt.fun_div hh.meromorphicAt)
  filter_upwards [hg.eventually_eq_zero_or_eventually_ne_zero.resolve_left hg₀,
    hh.eventually_eq_zero_or_eventually_ne_zero.resolve_left hh₀] with z hgz hhz
  exact div_ne_zero hgz hhz

/-- On a specified disk, nonidentity there suffices by the analytic identity
principle. On the smaller punctured disk both functions are nonzero. -/
theorem exists_sphereLaurent_div_on_ball {g h : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 R)) (hh : AnalyticOnNhd ℂ h (Metric.ball 0 R))
    (hg₀ : ¬ Set.EqOn g 0 (Metric.ball (0 : ℂ) R))
    (hh₀ : ¬ Set.EqOn h 0 (Metric.ball (0 : ℂ) R)) :
    ∃ (a : ℤ) (u : ℂ → ℂ) (r : ℝ), 0 < r ∧ r ≤ R ∧ AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      MeromorphicFrameRatio (fun z ↦ g z / h z) r a u ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → g z ≠ 0 ∧ h z ≠ 0 := by
  have hc := (convex_ball (0 : ℂ) R).isPreconnected
  have hm : (0 : ℂ) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  obtain ⟨a, u, s, hs, hu, hu₀, hl⟩ := exists_sphereLaurent_div (hg 0 hm) (hh 0 hm)
    (fun he ↦ hg₀ (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hm he))
    (fun he ↦ hh₀ (hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hm he))
  have hd := hl.mono (min_le_left s R)
  exact ⟨a, u, min s R, lt_min hs hR, min_le_right _ _, hu, hu₀, hd,
    fun _ hz hz₀ ↦ div_ne_zero_iff.mp (hd.ne_zero hz hz₀)⟩

end LeanK6.PeriodMaps.Sphere.Geo.Mark
