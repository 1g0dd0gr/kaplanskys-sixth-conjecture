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

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Choose
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Piecewise

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Extending a meromorphic projective germ (§4.6)

Clear all poles simultaneously and factor out the order of the resulting
vector-valued analytic germ. Projecting its nonzero leading vector gives a
limit for any continuous map invariant under nonzero rescaling. The given
arc and the meromorphic coordinates may have arbitrary values at zero.
-/

open Filter
open scoped Topology

namespace LeanK6.PeriodMaps.Sphere.Geo.ProjectiveArc

variable {I : Type*} [Finite I] {v : I → ℂ → ℂ}

/-- The power `N` clears the poles. The power `m` is the common vanishing
order after clearing them: the remaining vector has a nonzero coordinate
at zero. Individual coordinates may be identically zero. -/
theorem exists_lift_factorization (hv : ∀ i, MeromorphicAt (v i) 0)
    (hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (fun i ↦ v i t) ≠ 0) :
    ∃ (N m : ℕ) (w : ℂ → I → ℂ),
      (∀ i, AnalyticAt ℂ (fun t ↦ w t i) 0) ∧ w 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), t ^ N • (fun i ↦ v i t) = t ^ m • w t := by
  letI := Fintype.ofFinite I
  unfold MeromorphicAt at hv
  choose n hn using hv
  simp only [sub_zero] at hn
  let N := Finset.univ.sup n
  let g : ℂ → I → ℂ := fun t ↦ t ^ N • (fun i ↦ v i t)
  have hg : AnalyticAt ℂ g 0 := by
    apply AnalyticAt.pi (f := fun i t ↦ t ^ N • v i t)
    intro i
    have hi : n i ≤ N := Finset.le_sup (f := n) (Finset.mem_univ i)
    have hp : AnalyticAt ℂ (fun t : ℂ ↦ t ^ (N - n i)) 0 := analyticAt_id.pow _
    simpa only [← mul_smul, ← pow_add, Nat.sub_add_cancel hi] using hp.fun_smul (hn i)
  have hg₀ : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), g t = 0 := by
    intro hz
    obtain ⟨t, ht, hvt, hgt⟩ :=
      (eventually_mem_nhdsWithin.and (hne.and (hz.filter_mono nhdsWithin_le_nhds))).exists
    exact (smul_ne_zero (pow_ne_zero N (show t ≠ 0 from ht)) hvt) hgt
  obtain ⟨m, w, hw, hw₀, he⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hg₀
  refine ⟨N, m, w, ?_, hw₀, ?_⟩
  · exact (analyticAt_pi_iff (f := fun i t ↦ w t i)).mp hw
  · simpa only [sub_zero] using he

/-- An analytic representative of a punctured projective germ. -/
theorem exists_analytic_lift (hv : ∀ i, MeromorphicAt (v i) 0)
    (hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (fun i ↦ v i t) ≠ 0) :
    ∃ w : ℂ → I → ℂ, (∀ i, AnalyticAt ℂ (fun t ↦ w t i) 0) ∧ w 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∃ a : ℂ, a ≠ 0 ∧ w t = a • (fun i ↦ v i t) := by
  obtain ⟨N, m, w, hw, hw₀, he⟩ := exists_lift_factorization hv hne
  refine ⟨w, hw, hw₀, ?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht₀
  have ht' : t ≠ 0 := ht₀
  refine ⟨(t ^ m)⁻¹ * t ^ N, mul_ne_zero (inv_ne_zero (pow_ne_zero m ht'))
    (pow_ne_zero N ht'), ?_⟩
  rw [mul_smul, ht, inv_smul_smul₀ (pow_ne_zero m ht')]

variable {Z : Type*} [TopologicalSpace Z] {π : C({u : I → ℂ // u ≠ 0}, Z)}
  {q : ℂ → Z}

/-- Continuous projection of a meromorphic arc has a punctured limit.
The witness in `hq` only supplies nonvanishing where the projection is taken. -/
theorem exists_tendsto
    (hπ : ∀ (u : I → ℂ) (hu : u ≠ 0) (a : ℂ) (ha : a ≠ 0),
      π ⟨a • u, smul_ne_zero ha hu⟩ = π ⟨u, hu⟩)
    (hv : ∀ i, MeromorphicAt (v i) 0)
    (hq : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∃ ht : (fun i ↦ v i t) ≠ 0,
      q t = π ⟨fun i ↦ v i t, ht⟩) :
    ∃ z : Z, Tendsto q (𝓝[≠] (0 : ℂ)) (𝓝 z) := by
  obtain ⟨w, hw, hw₀, he⟩ :=
    exists_analytic_lift hv (hq.mono fun _ h ↦ h.choose)
  have hc : ContinuousAt w 0 := continuousAt_pi.mpr fun i ↦ (hw i).continuousAt
  refine ⟨π ⟨w 0, hw₀⟩, ?_⟩
  intro s hs
  have hpre : ∀ᶠ u in 𝓝 (⟨w 0, hw₀⟩ : {u : I → ℂ // u ≠ 0}), π u ∈ s :=
    π.continuous.continuousAt hs
  rw [nhds_subtype_eq_comap, eventually_comap] at hpre
  change ∀ᶠ t in 𝓝[≠] (0 : ℂ), q t ∈ s
  filter_upwards [hq, he, (hc.tendsto.eventually hpre).filter_mono nhdsWithin_le_nhds]
    with t ht hwt hst
  obtain ⟨ht₀, hqt⟩ := ht
  obtain ⟨a, ha, hea⟩ := hwt
  rw [hqt, ← hπ _ ht₀ a ha]
  exact hst _ hea.symm

/-- Change only the value at zero. The extension takes its central value
in every closed subset containing the punctured germ. -/
theorem exists_extension
    (hπ : ∀ (u : I → ℂ) (hu : u ≠ 0) (a : ℂ) (ha : a ≠ 0),
      π ⟨a • u, smul_ne_zero ha hu⟩ = π ⟨u, hu⟩)
    (hv : ∀ i, MeromorphicAt (v i) 0)
    (hq : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∃ ht : (fun i ↦ v i t) ≠ 0,
      q t = π ⟨fun i ↦ v i t, ht⟩) :
    ∃ Q : ℂ → Z, ContinuousAt Q 0 ∧ (∀ t ≠ 0, Q t = q t) ∧
      Tendsto q (𝓝[≠] (0 : ℂ)) (𝓝 (Q 0)) ∧
      ∀ S : Set Z, IsClosed S → (∀ᶠ t in 𝓝[≠] (0 : ℂ), q t ∈ S) → Q 0 ∈ S := by
  classical
  obtain ⟨z, hz⟩ := exists_tendsto hπ hv hq
  refine ⟨Function.update q 0 z, continuousAt_update_same.mpr hz,
    fun _ ht ↦ Function.update_of_ne ht _ _, ?_⟩
  rw [Function.update_self]
  exact ⟨hz, fun _ hS hm ↦ hS.mem_of_tendsto hz hm⟩

/-- A closed embedding lets us take the limit in the prescribed target. -/
theorem exists_tendsto_of_isClosedEmbedding
    {X : Type*} [TopologicalSpace X] {j : X → Z} (hj : Topology.IsClosedEmbedding j)
    {q : ℂ → X}
    (hπ : ∀ (u : I → ℂ) (hu : u ≠ 0) (a : ℂ) (ha : a ≠ 0),
      π ⟨a • u, smul_ne_zero ha hu⟩ = π ⟨u, hu⟩)
    (hv : ∀ i, MeromorphicAt (v i) 0)
    (hq : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∃ ht : (fun i ↦ v i t) ≠ 0,
      j (q t) = π ⟨fun i ↦ v i t, ht⟩) :
    ∃ x : X, Tendsto q (𝓝[≠] (0 : ℂ)) (𝓝 x) := by
  obtain ⟨z, hz⟩ := exists_tendsto (q := j ∘ q) hπ hv hq
  obtain ⟨x, rfl⟩ := hj.isClosed_range.mem_of_tendsto hz
    (Eventually.of_forall fun t ↦ ⟨q t, rfl⟩)
  exact ⟨x, hj.tendsto_nhds_iff.mpr hz⟩

end LeanK6.PeriodMaps.Sphere.Geo.ProjectiveArc
