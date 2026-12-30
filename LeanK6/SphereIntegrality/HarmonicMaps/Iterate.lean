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

public import LeanK6.SphereIntegrality.HarmonicMaps.Mix

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The fixed point at a positive width -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.Net

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {A : ClosedHermitianForm Γ X} {s : A.Scale}

/-- Invariant continuous functions are bounded. -/
theorem inv_bdd {f : X → ℝ} (hf : Cts s.net f) (inv : ∀ (g : Γ) x, f (g • x) = f x) : ∃ S, 0 ≤ S ∧ ∀ x, f x ≤ S := by
  let _ := A.top
  obtain ⟨C, cC, hC⟩ := A.compact
  obtain ⟨S, hS⟩ := cC.exists_bound_of_continuousOn (cts_iff.mp hf).continuousOn
  refine ⟨max S 0, le_max_right _ _, fun x => ?_⟩
  obtain ⟨g, hg⟩ := hC x
  rw [← inv g]
  exact (le_abs_self _).trans ((hS _ hg).trans (le_max_left _ _))

theorem cts_dist {Y : Type*} [MetricSpace Y] {U V : X → Y} (hU : Cts s.net U) (hV : Cts s.net V) : Cts s.net fun x => dist (U x) (V x) :=
  fun i g => continuous_dist.comp_continuousOn ((hU i g).prodMk (hV i g))

variable [MeasurableSpace A.E] [BorelSpace A.E]

/-- A fixed point of the barycentres. -/
structure Sol {Y : Type} [MetricSpace Y] [Hadamard Y] [SMul Γ Y] (s : A.Scale) (h ε : ℝ) (u₀ U : X → Y) : Prop where
  next : Next (s := s) h ε u₀ U U
  equi : ∀ (g : Γ) x, U (g • x) = g • U x
  mem : ∀ C : Set Y, IsClosed C → Conv C → (∀ x, u₀ x ∈ C) → ∀ x, U x ∈ C

variable (s) in
theorem exists_sol : ∃ h₁, 0 < h₁ ∧ ∀ h, 0 < h → h < h₁ → ∀ (Y : Type) [MetricSpace Y] [Hadamard Y] [ProperSpace Y] [MulAction Γ Y]
    [IsIsometricSMul Γ Y] (ε : ℝ) (u₀ : X → Y), Cts s.net u₀ → (∀ (g : Γ) x, u₀ (g • x) = g • u₀ x) → 0 < ε → ε ≤ 1 →
      ∃ U, Sol s h ε u₀ U := by
  obtain ⟨h₁, h₁0, H₁⟩ := kmass_pos s
  obtain ⟨h₂, h₂0, H₂⟩ := next_cts s
  refine ⟨min h₁ h₂, lt_min h₁0 h₂0, fun h h0 hh Y _ _ _ _ _ ε u₀ hu e₀ ε0 ε1 => ?_⟩
  have pos := H₁ h h0 (hh.trans_le (min_le_left _ _))
  let G := {U : X → Y // Cts s.net U ∧ ∀ (g : Γ) x, U (g • x) = g • U x}
  have nx (U : G) : ∃ V : G, Next (s := s) h ε u₀ U.1 V.1 := by
    obtain ⟨V, n⟩ := exists_next u₀ pos U.2.1 ε0.le ε1
    have e := n.equi e₀ U.2.2
    exact ⟨⟨V, H₂ h h0 (hh.trans_le (min_le_right _ _)) Y ε u₀ U.1 V n hu e, e⟩, n⟩
  choose Φ hΦ using nx
  have far (U V : G) : ∃ S, 0 ≤ S ∧ ∀ x, dist (U.1 x) (V.1 x) ≤ S :=
    inv_bdd (cts_dist U.2.1 V.2.1) fun g x => by rw [U.2.2, V.2.2, dist_smul]
  let W (n : ℕ) : G := Φ^[n] ⟨u₀, hu, e₀⟩
  have W1 (n : ℕ) : W (n+1) = Φ (W n) := Function.iterate_succ_apply' _ _ _
  obtain ⟨S, S0, hS⟩ := far (W 0) (W 1)
  have r1 : 1-ε < 1 := by linarith
  have r0 : 0 ≤ 1-ε := by linarith
  have geo (n : ℕ) : ∀ x, dist ((W n).1 x) ((W (n+1)).1 x) ≤ S*(1-ε)^n := by
    induction n with
    | zero => simpa using hS
    | succ n ih =>
      intro x
      have := (hΦ (W n)).contract (hΦ (W (n+1))) ih x
      rw [← W1, ← W1] at this
      exact this.trans_eq (by ring)
  choose U hU using fun x => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1-ε) S r1 fun n => geo n x)
  have near (n : ℕ) (x : X) : dist ((W n).1 x) (U x) ≤ S*(1-ε)^n/(1-(1-ε)) :=
    dist_le_of_le_geometric_of_tendsto (1-ε) S r1 (fun n => geo n x) (hU x) n
  have lim : Tendsto (fun n : ℕ => S*(1-ε)^n/(1-(1-ε))) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).const_mul S).div_const (1-(1-ε))
  have cU : Cts s.net U := by
    let _ := A.top
    refine cts_iff.mpr (TendstoUniformly.continuous (F := fun n => (W n).1) (p := atTop) ?_ (.of_forall fun n => cts_iff.mp (W n).2.1))
    refine Metric.tendstoUniformly_iff.mpr fun η η0 => ?_
    filter_upwards [lim.eventually (gt_mem_nhds η0)] with n hn x
    rw [dist_comm]
    exact (near n x).trans_lt hn
  have eU (g : Γ) (x : X) : U (g • x) = g • U x := by
    refine tendsto_nhds_unique (hU (g • x)) ?_
    have := ((isometry_smul Y g).continuous.tendsto (U x)).comp (hU x)
    refine this.congr fun n => ?_
    rw [Function.comp_apply, (W n).2.2]
  have fix : (Φ ⟨U, cU, eU⟩).1 = U := by
    funext x
    refine tendsto_nhds_unique ?_ ((tendsto_add_atTop_iff_nat 1).mpr (hU x))
    have t := lim.const_mul (1-ε)
    rw [mul_zero] at t
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) t)
    rw [W1]
    exact (hΦ (W n)).contract (hΦ ⟨U, cU, eU⟩) (near n) x
  refine ⟨U, ?_, eU, fun C cl hC h₀ x => ?_⟩
  · have := hΦ ⟨U, cU, eU⟩
    rwa [fix] at this
  · refine cl.mem_of_tendsto (hU x) (.of_forall fun n => ?_)
    have : ∀ x, (W n).1 x ∈ C := by
      induction n with
      | zero => exact h₀
      | succ n ih => rw [W1]; exact (hΦ (W n)).mem cl hC h₀ ih
    exact this x
end HarmonicMaps
