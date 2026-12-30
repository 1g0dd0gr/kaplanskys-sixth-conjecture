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

public import LeanK6.SphereIntegrality.HarmonicMaps.Uniform

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The limit of the fixed points at width zero -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.Net

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {A : ClosedHermitianForm Γ X} (s : A.Scale)

/-- The oscillation controls the distance between any two points. -/
theorem osc_far (x₀ x : X) : ∃ N : ℕ, ∀ {Y : Type} [PseudoMetricSpace Y] [MulAction Γ Y] [IsIsometricSMul Γ Y] (U : X → Y),
    (∀ (g : Γ) x, U (g • x) = g • U x) → ∀ M, Osc s U M → dist (U x) (U x₀) ≤ N*M := by
  let _ := A.top
  have _ := A.conn
  let S : Set X := {x | ∃ N : ℕ, ∀ {Y : Type} [PseudoMetricSpace Y] [MulAction Γ Y] [IsIsometricSMul Γ Y] (U : X → Y),
    (∀ (g : Γ) x, U (g • x) = g • U x) → ∀ M, Osc s U M → dist (U x) (U x₀) ≤ N*M}
  have near (p : X) : ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ x' ∈ V, x ∈ S → x' ∈ S := by
    obtain ⟨g, i, h⟩ := net_nhds (s := s) p
    refine ⟨_, h, ?_⟩
    rintro x ⟨z, hz, rfl⟩ x' ⟨z', hz', rfl⟩ ⟨N, hN⟩
    refine ⟨N+1, fun U eU M hM => ?_⟩
    have a := hN U eU M hM
    have b := hM i z' (ball_subset_closedBall hz') z (ball_subset_closedBall hz)
    have c := dist_triangle (U (g • s.net.c i z')) (U (g • s.net.c i z)) (U x₀)
    rw [eU g (s.net.c i z'), eU g (s.net.c i z), dist_smul] at c
    rw [eU g (s.net.c i z)] at a
    rw [eU g (s.net.c i z')]
    push_cast
    linarith
  have o : IsOpen S := isOpen_iff_mem_nhds.mpr fun p hp => by
    obtain ⟨V, hV, h⟩ := near p
    exact mem_of_superset hV fun x hx => h p (mem_of_mem_nhds hV) x hx hp
  have c : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr fun p hp => by
    obtain ⟨V, hV, h⟩ := near p
    exact mem_of_superset hV fun x hx hs => hp (h x hx p (mem_of_mem_nhds hV) hs)
  have u : S = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp c, o⟩ ⟨x₀, 0, fun U _ M _ => by simp⟩
  exact (u ▸ mem_univ x : x ∈ S)

variable [MeasurableSpace A.E] [BorelSpace A.E]

/-- The fixed points and their limit. -/
structure Lim {Y : Type} [MetricSpace Y] [Hadamard Y] [SMul Γ Y] (u₀ : X → Y) (U : ℝ → X → Y) (F : Filter ℝ) (u : X → Y) : Prop where
  ne : F.NeBot
  le : F ≤ 𝓝[>] 0
  sol : ∀ᶠ h in F, Sol s h (h^3) u₀ (U h)
  equi : ∀ (g : Γ) x, u (g • x) = g • u x
  mem : ∀ C : Set Y, IsClosed C → Conv C → (∀ x, u₀ x ∈ C) → ∀ x, u x ∈ C
  loc : ∀ p, ∃ K ρ, 0 ≤ K ∧ 0 < ρ ∧ ρ < A.r p ∧
    (∀ y ∈ closedBall (0 : A.E) ρ, ∀ y' ∈ closedBall (0 : A.E) ρ, dist (u (A.c p y)) (u (A.c p y')) ≤ K*‖y-y'‖) ∧
    (∀ᶠ h in F, ∀ y ∈ closedBall (0 : A.E) ρ, ∀ y' ∈ closedBall (0 : A.E) ρ, dist (U h (A.c p y)) (U h (A.c p y')) ≤ K*(‖y-y'‖+h)) ∧
    ∀ η, 0 < η → ∀ᶠ h in F, ∀ y ∈ closedBall (0 : A.E) ρ, dist (U h (A.c p y)) (u (A.c p y)) ≤ η

theorem exists_limit {Y : Type} [MetricSpace Y] [Hadamard Y] [ProperSpace Y] [MulAction Γ Y] [IsIsometricSMul Γ Y] {u₀ : X → Y} (hu : Cts s.net u₀)
    (e₀ : ∀ (g : Γ) x, u₀ (g • x) = g • u₀ x) {Λ : ℝ}
    (lip : ∀ i, ∀ z ∈ closedBall (0 : A.E) 3, ∀ z' ∈ closedBall (0 : A.E) 3, dist (u₀ (s.net.c i z)) (u₀ (s.net.c i z')) ≤ Λ*‖z-z'‖)
    {D : Set Y} (cD : IsClosed D) (hD : Conv D) (uD : ∀ x, u₀ x ∈ D) (S : Finset Γ)
    (prop : ∀ C : ℝ, Bornology.IsBounded {y | y ∈ D ∧ ∀ g ∈ S, dist (g • y) y ≤ C}) :
    ∃ U F u, Lim s u₀ U F u := by
  classical
  obtain ⟨C, h₁, C0, h₁0, hC⟩ := osc_bound s hu e₀ lip
  obtain ⟨h₂, h₂0, ex⟩ := exists_sol s
  have ex' (h : ℝ) : ∃ U : X → Y, 0 < h → h < min h₁ (min h₂ 1) → Sol s h (h^3) u₀ U := by
    by_cases hh : 0 < h ∧ h < min h₁ (min h₂ 1)
    · have a := lt_min_iff.mp hh.2
      have b := lt_min_iff.mp a.2
      obtain ⟨U, hU⟩ := ex h hh.1 b.1 Y (h^3) u₀ hu e₀ (pow_pos hh.1 3) (pow_le_one₀ hh.1.le b.2.le)
      exact ⟨U, fun _ _ => hU⟩
    · exact ⟨u₀, fun a b => (hh ⟨a, b⟩).elim⟩
  choose U hU using ex'
  let F : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] (0 : ℝ))
  have Fle : (F : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have small {t : ℝ} (t0 : 0 < t) : ∀ᶠ h in (F : Filter ℝ), 0 < h ∧ h < t := Fle (Ioo_mem_nhdsGT t0)
  have sol : ∀ᶠ h in (F : Filter ℝ), Sol s h (h^3) u₀ (U h) :=
    (small (lt_min h₁0 (lt_min h₂0 one_pos))).mono fun h hh => hU h hh.1 hh.2
  have osc : ∀ᶠ h in (F : Filter ℝ), Osc s (U h) C :=
    ((small h₁0).and sol).mono fun h hh => hC h hh.1.1 hh.1.2 (U h) hh.2
  -- the values stay in a compact set
  have bdd (x : X) : ∃ K : Set Y, IsCompact K ∧ ∀ᶠ h in (F : Filter ℝ), U h x ∈ K := by
    choose N hN using fun g : Γ => osc_far s x (g • x)
    let T : ℝ := ∑ g ∈ S, (N g : ℝ)*C
    refine ⟨_, (prop T).isCompact_closure, (sol.and osc).mono fun h hh => subset_closure ⟨hh.1.mem D cD hD uD x, fun g hg => ?_⟩⟩
    have := hN g (U h) hh.1.equi C hh.2
    rw [hh.1.equi] at this
    exact this.trans (Finset.single_le_sum (f := fun g => (N g : ℝ)*C) (fun g _ => by positivity) hg)
  have lim (x : X) : ∃ y, Tendsto (fun h => U h x) F (𝓝 y) := by
    obtain ⟨K, cK, hK⟩ := bdd x
    obtain ⟨y, -, hy⟩ := cK.ultrafilter_le_nhds (F.map fun h => U h x) (le_principal_iff.mpr hK)
    exact ⟨y, hy⟩
  choose u hu' using lim
  have h0 : Tendsto (fun h : ℝ => h) F (𝓝 0) := Fle.trans nhdsWithin_le_nhds
  refine ⟨U, F, u, F.neBot, Fle, sol, fun g x => ?_, fun C cl hC h₀ x => cl.mem_of_tendsto (hu' x) (sol.mono fun h hh => hh.mem C cl hC h₀ x), fun p => ?_⟩
  · refine tendsto_nhds_unique (hu' (g • x)) ((((isometry_smul Y g).continuous.tendsto (u x)).comp (hu' x)).congr' (sol.mono fun h hh => ?_))
    exact (hh.equi g x).symm
  · obtain ⟨K, ρ, h₃, K0, ρ0, hρ, h₃0, H⟩ := hold_net (s := s) p
    let M := C+12*|Λ|
    have M0 : 0 < M := by positivity
    have ou : Osc s u₀ M := fun j z hz z' hz' => by
      refine (lip j z (closedBall_subset_closedBall (by norm_num) hz) z' (closedBall_subset_closedBall (by norm_num) hz')).trans ?_
      rw [mem_closedBall_zero_iff] at hz hz'
      have := norm_sub_le z z'
      nlinarith [le_abs_self Λ, abs_nonneg Λ, norm_nonneg (z-z')]
    have hk : ∀ᶠ h in (F : Filter ℝ), ∀ y ∈ closedBall (0 : A.E) ρ, ∀ y' ∈ closedBall (0 : A.E) ρ,
        dist (U h (A.c p y)) (U h (A.c p y')) ≤ K*M*(‖y-y'‖+h) := by
      filter_upwards [small h₃0, sol, osc] with h a b c
      exact H h a.1 a.2 Y u₀ (U h) e₀ b.equi b.next M M0 (c.mono (by simp only [M]; linarith [show 0 ≤ 12*|Λ| by positivity])) ou
    have li : ∀ y ∈ closedBall (0 : A.E) ρ, ∀ y' ∈ closedBall (0 : A.E) ρ, dist (u (A.c p y)) (u (A.c p y')) ≤ K*M*‖y-y'‖ := fun y hy y' hy' => by
      have t := (h0.const_add ‖y-y'‖).const_mul (K*M)
      rw [add_zero] at t
      exact le_of_tendsto_of_tendsto ((hu' _).dist (hu' _)) t (hk.mono fun h hh => hh y hy y' hy')
    refine ⟨K*M, ρ, by positivity, ρ0, hρ, li, hk, fun η η0 => ?_⟩
    have δ0 : 0 < η/(4*(K*M+1)) := by positivity
    obtain ⟨t, ts, ft, ct⟩ := (isCompact_closedBall (0 : A.E) ρ).finite_cover_balls δ0
    have pt : ∀ᶠ h in (F : Filter ℝ), ∀ y ∈ t, dist (U h (A.c p y)) (u (A.c p y)) < η/4 :=
      (eventually_all_finite ft).mpr fun y _ => (hu' (A.c p y)).eventually (ball_mem_nhds _ (by positivity))
    filter_upwards [hk, pt, small δ0] with h a b c y hy
    obtain ⟨y', hy', hd⟩ := mem_iUnion₂.mp (ct hy)
    rw [mem_ball, dist_eq_norm] at hd
    have k₁ := a y hy y' (ts hy')
    have k₂ := b y' hy'
    have k₃ := li y' (ts hy') y hy
    rw [norm_sub_rev] at k₃
    have k₄ := dist_triangle4 (U h (A.c p y)) (U h (A.c p y')) (u (A.c p y')) (u (A.c p y))
    have KM : 0 ≤ K*M := by positivity
    have e : (K*M+1)*(η/(4*(K*M+1))) = η/4 := by field_simp
    nlinarith [norm_nonneg (y-y')]
end HarmonicMaps
