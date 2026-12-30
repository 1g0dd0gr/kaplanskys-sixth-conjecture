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

public import LeanK6.SphereIntegrality.HarmonicMaps.Hold
public import LeanK6.SphereIntegrality.HarmonicMaps.Iterate

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The oscillation in the charts of the net -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.Net

/-- A number of steps between the points of a compact convex set, for a cover by neighbourhoods. -/
theorem links {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (cK : IsCompact K) (hK : Convex ℝ K) (V : E → Set E)
    (hV : ∀ z ∈ K, V z ∈ 𝓝 z) : ∃ N : ℕ, ∀ {Y : Type} [PseudoMetricSpace Y] (f : E → Y) (M : ℝ),
      (∀ z ∈ K, ∀ x ∈ V z, ∀ x' ∈ V z, dist (f x) (f x') ≤ M) → ∀ x ∈ K, ∀ x' ∈ K, dist (f x) (f x') ≤ N*M := by
  obtain ⟨δ, δ0, hδ⟩ := lebesgue_number_lemma_of_metric (c := fun z : K => interior (V z)) cK (fun _ => isOpen_interior)
    fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_interior_iff_mem_nhds.mpr (hV z hz)⟩
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp cK.isBounded
  obtain ⟨n, hn⟩ := exists_nat_gt (D/δ)
  refine ⟨n+1, fun f M hf x hx x' hx' => ?_⟩
  have n0 : (0 : ℝ) < (n+1 : ℕ) := by positivity
  let g (k : ℕ) : E := x+((k : ℝ)/(n+1 : ℕ)) • (x'-x)
  have mg (k : ℕ) (hk : k ≤ n+1) : g k ∈ K := by
    have e : g k = (1-(k : ℝ)/(n+1 : ℕ)) • x+((k : ℝ)/(n+1 : ℕ)) • x' := by simp only [g]; module
    rw [e]
    have : (k : ℝ)/(n+1 : ℕ) ≤ 1 := by rw [div_le_one n0]; exact_mod_cast hk
    exact hK hx hx' (by linarith) (by positivity) (by ring)
  have st (k : ℕ) (hk : k < n+1) : dist (f (g k)) (f (g (k+1))) ≤ M := by
    obtain ⟨⟨y, hy⟩, sub⟩ := hδ (g k) (mg k hk.le)
    refine hf y hy _ (interior_subset (sub (mem_ball_self δ0))) _ (interior_subset (sub ?_))
    have e : g (k+1)-g k = ((n+1 : ℕ) : ℝ)⁻¹ • (x'-x) := by simp only [g]; push_cast; module
    rw [mem_ball, dist_eq_norm, e, norm_smul, norm_inv, Real.norm_of_nonneg n0.le, inv_mul_lt_iff₀ n0, ← dist_eq_norm]
    have := hD hx' hx
    rw [div_lt_iff₀ δ0] at hn
    push_cast
    linarith
  have := dist_le_range_sum_of_dist_le (f := fun k => f (g k)) (d := fun _ => M) (n+1) fun {k} hk => st k hk
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  have e0 : g 0 = x := by simp [g]
  have e1 : g (n+1) = x' := by simp only [g]; rw [div_self n0.ne', one_smul, add_sub_cancel]
  rwa [e0, e1] at this

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {A : ClosedHermitianForm Γ X} {s : A.Scale}

/-- A bound of the oscillation in the charts of the net. -/
def Osc {Y : Type} [PseudoMetricSpace Y] (s : A.Scale) (U : X → Y) (M : ℝ) : Prop :=
  ∀ i, ∀ z ∈ closedBall (0 : A.E) 2, ∀ z' ∈ closedBall (0 : A.E) 2, dist (U (s.net.c i z)) (U (s.net.c i z')) ≤ M

/-- The charts of the net contain neighbourhoods. -/
theorem net_nhds (p : X) : ∃ (g : Γ) (i : s.net.ι), letI := A.top; {x | ∃ z ∈ ball (0 : A.E) 2, x = g • s.net.c i z} ∈ 𝓝 p := by
  let _ := A.top
  obtain ⟨g, i, z, hz, e⟩ := s.net.cover p
  refine ⟨g, i, ?_⟩
  have o : IsOpen (s.net.c i '' ball (0 : A.E) 2) := by
    have := s.pos i.1
    have e₁ : s.net.c i '' ball (0 : A.E) 2 = A.c i.1 '' ((fun z : A.E => s.δ i.1 • z) '' ball 0 2) := by rw [image_image]; rfl
    rw [e₁]
    refine A.image _ _ ?_ ((isOpenMap_smul₀ this.ne') _ isOpen_ball)
    rintro _ ⟨z, hz, rfl⟩
    exact s.mem (by norm_num) hz
  have c := A.smul_cont g⁻¹
  refine mem_of_superset ((o.preimage c).mem_nhds ⟨z, ball_subset_ball (by norm_num) hz, by simp only [← e, inv_smul_smul]⟩) ?_
  rintro x ⟨z, hz, ez⟩
  exact ⟨z, hz, by rw [ez, smul_inv_smul]⟩

/-- The oscillation in a compact convex set of a chart. -/
theorem osc_chart (p : X) {r : ℝ} (hr : r < A.r p) : ∃ N : ℕ, ∀ {Y : Type} [PseudoMetricSpace Y] [MulAction Γ Y] [IsIsometricSMul Γ Y]
    (U : X → Y), (∀ (g : Γ) x, U (g • x) = g • U x) → ∀ M, Osc s U M → ∀ y ∈ closedBall (0 : A.E) r, ∀ y' ∈ closedBall (0 : A.E) r,
      dist (U (A.c p y)) (U (A.c p y')) ≤ N*M := by
  let _ := A.top
  choose g i h using fun x : X => net_nhds (s := s) x
  obtain ⟨N, hN⟩ := links (isCompact_closedBall (0 : A.E) r) (convex_closedBall _ _)
    (fun y => {y' | ∃ z ∈ ball (0 : A.E) 2, A.c p y' = g (A.c p y) • s.net.c (i (A.c p y)) z}) fun y hy =>
      ((A.cont p).continuousAt (isOpen_ball.mem_nhds (closedBall_subset_ball hr hy))).preimage_mem_nhds (h (A.c p y))
  refine ⟨N, fun U eU M hM => hN (fun y => U (A.c p y)) M ?_⟩
  rintro z hz x ⟨a, ha, ea⟩ x' ⟨a', ha', ea'⟩
  simp only [ea, ea', eU, dist_smul]
  exact hM _ a (ball_subset_closedBall ha) a' (ball_subset_closedBall ha')

theorem Osc.mono {Y : Type} [PseudoMetricSpace Y] {U : X → Y} {M M' : ℝ} (h : Osc s U M) (le : M ≤ M') : Osc s U M' :=
  fun i z hz z' hz' => (h i z hz z' hz').trans le

variable [MeasurableSpace A.E] [BorelSpace A.E]

/-- The estimate at a point, for the oscillation in the net. -/
theorem hold_net (p : X) : ∃ K ρ h₁ : ℝ, 0 ≤ K ∧ 0 < ρ ∧ ρ < A.r p ∧ 0 < h₁ ∧ ∀ h, 0 < h → h < h₁ → ∀ (Y : Type) [MetricSpace Y] [Hadamard Y] [ProperSpace Y]
    [MulAction Γ Y] [IsIsometricSMul Γ Y] (u₀ U : X → Y), (∀ (g : Γ) x, u₀ (g • x) = g • u₀ x) → (∀ (g : Γ) x, U (g • x) = g • U x) →
      Next (s := s) h (h^3) u₀ U U → ∀ M : ℝ, 0 < M → Osc s U M → Osc s u₀ M →
        ∀ y ∈ closedBall (0 : A.E) ρ, ∀ y' ∈ closedBall (0 : A.E) ρ, dist (U (A.c p y)) (U (A.c p y')) ≤ K*M*(‖y-y'‖+h) := by
  obtain ⟨w⟩ := exists_walk s p
  have r0 := w.r0
  obtain ⟨K, ρ, h₁, K0, ρ0, hρ, h₁0, H⟩ := w.hold
  obtain ⟨N, hN⟩ := osc_chart (s := s) p (r := w.r) (by linarith [w.room])
  refine ⟨K*(N+1), ρ, h₁, by positivity, ρ0, by linarith [w.room], h₁0, fun h h0 hh Y _ _ _ _ _ u₀ U e₀ eU n M M0 oU ou y hy y' hy' => ?_⟩
  have b : (N : ℝ)*M ≤ (N+1)*M := by nlinarith
  have := H h h0 hh Y u₀ U n ((N+1)*M) (by positivity) (fun y hy y' hy' => (hN U eU M oU y hy y' hy').trans b)
    (fun y hy y' hy' => (hN u₀ e₀ M ou y hy y' hy').trans b) y hy y' hy'
  exact this.trans_eq (by ring)

/-- Below a fixed distance the oscillation is small. -/
theorem osc_small (i : s.net.ι) {η : ℝ} (η0 : 0 < η) : ∃ c h₁ : ℝ, 0 < c ∧ 0 < h₁ ∧ ∀ h, 0 < h → h < h₁ → ∀ (Y : Type) [MetricSpace Y] [Hadamard Y] [ProperSpace Y]
    [MulAction Γ Y] [IsIsometricSMul Γ Y] (u₀ U : X → Y), (∀ (g : Γ) x, u₀ (g • x) = g • u₀ x) → (∀ (g : Γ) x, U (g • x) = g • U x) →
      Next (s := s) h (h^3) u₀ U U → ∀ M : ℝ, 0 < M → Osc s U M → Osc s u₀ M →
        ∀ z ∈ closedBall (0 : A.E) 2, ∀ z', dist z' z < c → dist (U (s.net.c i z)) (U (s.net.c i z')) ≤ η*M := by
  let _ := A.top
  refine (isCompact_closedBall (0 : A.E) 2).induction_on (p := fun T => ∃ c h₁ : ℝ, 0 < c ∧ 0 < h₁ ∧ ∀ h, 0 < h → h < h₁ → ∀ (Y : Type) [MetricSpace Y] [Hadamard Y] [ProperSpace Y]
    [MulAction Γ Y] [IsIsometricSMul Γ Y] (u₀ U : X → Y), (∀ (g : Γ) x, u₀ (g • x) = g • u₀ x) → (∀ (g : Γ) x, U (g • x) = g • U x) →
      Next (s := s) h (h^3) u₀ U U → ∀ M : ℝ, 0 < M → Osc s U M → Osc s u₀ M →
        ∀ z ∈ T, ∀ z', dist z' z < c → dist (U (s.net.c i z)) (U (s.net.c i z')) ≤ η*M) ?_ ?_ ?_ ?_
  · exact ⟨1, 1, one_pos, one_pos, by simp⟩
  · rintro T T' sub ⟨c, h₁, c0, h0, H⟩
    exact ⟨c, h₁, c0, h0, fun h a b Y _ _ _ _ _ u₀ U e₀ eU n M M0 oU ou z hz => H h a b Y u₀ U e₀ eU n M M0 oU ou z (sub hz)⟩
  · rintro T T' ⟨c, h₁, c0, h0, H⟩ ⟨c', h₁', c0', h0', H'⟩
    refine ⟨min c c', min h₁ h₁', lt_min c0 c0', lt_min h0 h0', fun h a b Y _ _ _ _ _ u₀ U e₀ eU n M M0 oU ou z hz z' hz' => ?_⟩
    rcases hz with hz | hz
    · exact H h a (b.trans_le (min_le_left _ _)) Y u₀ U e₀ eU n M M0 oU ou z hz z' (hz'.trans_le (min_le_left _ _))
    · exact H' h a (b.trans_le (min_le_right _ _)) Y u₀ U e₀ eU n M M0 oU ou z hz z' (hz'.trans_le (min_le_right _ _))
  · intro z hz
    obtain ⟨K, ρ, h₁, K0, ρ0, hρ, h₁0, H⟩ := hold_net (s := s) (s.net.c i z)
    set p := s.net.c i z with hp
    let ρ' := min ρ (η/(4*(K+1)))
    have ρ'0 : 0 < ρ' := lt_min ρ0 (by positivity)
    have ci : ContinuousAt (s.net.c i) z := by
      have c₁ : Continuous fun z : A.E => s.δ i.1 • z := by fun_prop
      exact ContinuousAt.comp (g := A.c i.1) ((A.cont _).continuousAt (isOpen_ball.mem_nhds (s.mem (p := i.1) (R := 4) (by norm_num) (closedBall_subset_ball (by norm_num) hz)))) c₁.continuousAt
    have o : A.c p '' ball 0 ρ' ∈ 𝓝 p := (A.image p _ (ball_subset_ball ((min_le_left _ _).trans hρ.le)) isOpen_ball).mem_nhds ⟨0, mem_ball_self ρ'0, A.centre p⟩
    obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.mp (ci.preimage_mem_nhds o)
    refine ⟨ball z (δ/2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)), δ/2, min h₁ (η/(4*(K+1))), by positivity, lt_min h₁0 (by positivity),
      fun h h0 hh Y _ _ _ _ _ u₀ U e₀ eU n M M0 oU ou x hx x' hx' => ?_⟩
    obtain ⟨y, hy, ey⟩ := hδ (ball_subset_ball (by linarith) hx)
    obtain ⟨y', hy', ey'⟩ := hδ (show x' ∈ ball z δ by
      rw [mem_ball] at hx ⊢
      linarith [dist_triangle x' x z])
    have hyρ := ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_left ρ _)) hy
    have hyρ' := ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_left ρ _)) hy'
    have k := H h h0 (hh.trans_le (min_le_left _ _)) Y u₀ U e₀ eU n M M0 oU ou y hyρ y' hyρ'
    rw [ey, ey'] at k
    refine k.trans ?_
    have hh2 := hh.trans_le (min_le_right _ _)
    have a₁ := (mem_ball_zero_iff.mp hy).trans_le (min_le_right _ _)
    have a₂ := (mem_ball_zero_iff.mp hy').trans_le (min_le_right _ _)
    have a₃ := norm_sub_le y y'
    have t : ‖y-y'‖+h ≤ 4*(η/(4*(K+1))) := by linarith
    have t' : 4*(η/(4*(K+1))) = η/(K+1) := by field_simp
    rw [t', le_div_iff₀ (by positivity)] at t
    have : K*(‖y-y'‖+h) ≤ η := by nlinarith [norm_nonneg (y-y')]
    nlinarith
end HarmonicMaps
