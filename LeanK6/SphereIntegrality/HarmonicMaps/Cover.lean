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

public import LeanK6.SphereIntegrality.HarmonicMaps.Drift
public import LeanK6.SphereIntegrality.HarmonicMaps.Mean

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The averages of a map for the kernel -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.Net
open scoped ContDiff RealInnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {A : ClosedHermitianForm Γ X}

/-- Finitely many small charts cover the manifold up to the group. -/
theorem exists_centres (r : X → ℝ) (r0 : ∀ p, 0 < r p) (hr : ∀ p, r p ≤ A.r p) :
    ∃ S : Finset X, ∀ x, ∃ (g : Γ), ∃ p ∈ S, ∃ y ∈ ball (0 : A.E) (r p), x = g • A.c p y := by
  let _ := A.top
  obtain ⟨C, cC, hC⟩ := A.compact
  have o (q : X) : IsOpen (A.c q '' ball 0 (r q)) := A.image q _ (ball_subset_ball (hr q)) isOpen_ball
  obtain ⟨S, -, hS⟩ := cC.elim_nhds_subcover (fun q => A.c q '' ball 0 (r q)) fun q _ => (o q).mem_nhds ⟨0, mem_ball_self (r0 q), A.centre q⟩
  refine ⟨S, fun x => ?_⟩
  obtain ⟨g, hg⟩ := hC x
  obtain ⟨q, hq, y, hy, e⟩ := mem_iUnion₂.mp (hS hg)
  exact ⟨g⁻¹, q, hq, y, hy, by rw [e, inv_smul_smul]⟩

/-- A property of small widths which holds near every point holds everywhere. -/
theorem uniform {P : ℝ → X → Prop} (inv : ∀ h (g : Γ) x, P h x → P h (g • x))
    (loc : ∀ p, ∃ r, 0 < r ∧ ∃ h₁, 0 < h₁ ∧ ∀ h, 0 < h → h < h₁ → ∀ y ∈ ball (0 : A.E) r, P h (A.c p y)) :
    ∃ h₁, 0 < h₁ ∧ ∀ h, 0 < h → h < h₁ → ∀ x, P h x := by
  choose r r0 h₁ h₁0 H using loc
  obtain ⟨S, hS⟩ := exists_centres (A := A) (fun p => min (r p) (A.r p)) (fun p => lt_min (r0 p) (A.pos p)) fun p => min_le_right _ _
  have : ∃ h₂, 0 < h₂ ∧ ∀ p ∈ S, h₂ ≤ h₁ p := by
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert a S ha ih =>
      by_cases hs : S.Nonempty
      · refine ⟨min (h₁ a) (S.inf' hs h₁), lt_min (h₁0 a) ((Finset.lt_inf'_iff hs).mpr fun p _ => h₁0 p), fun p hp => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (Finset.inf'_le _ hp)
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        exact ⟨h₁ a, h₁0 a, fun p hp => by rw [Finset.mem_insert] at hp; rcases hp with rfl | hp; exacts [le_rfl, absurd hp (Finset.notMem_empty _)]⟩
  obtain ⟨h₂, h₂0, hh₂⟩ := this
  refine ⟨h₂, h₂0, fun h h0 hh x => ?_⟩
  obtain ⟨g, p, hp, y, hy, rfl⟩ := hS x
  exact inv _ _ _ (H p h h0 (hh.trans_le (hh₂ p hp)) y (ball_subset_ball (min_le_left _ _) hy))

variable (s : A.Scale) [MeasurableSpace A.E] [BorelSpace A.E]

/-- The mass of the kernel. -/
def mass (h : ℝ) (x : X) : ℝ := (heat s h).op (cur s) (fun _ => 1) x

theorem mass_inv (h : ℝ) (g : Γ) (x : X) : mass s h (g • x) = mass s h x := (heat s h).op_move (cur s) _ g x

variable {s}
namespace Walk
variable {p : X} (w : Walk s p)

/-- The mass in the chart. -/
def tot (h : ℝ) (y : A.E) : ℝ := ∫ ζ, w.g (h, y, ζ)

theorem mass_eq {h : ℝ} (h0 : 0 < h) (hh : h < w.h₀) {y : A.E} (hy : y ∈ ball (0 : A.E) w.r) :
    mass s h (A.c p y) = h^finrank ℝ A.E*w.tot h y := by
  rw [mass, w.eq h h0 hh y hy _ (Cts.const _ _)]
  simp only [mul_one, tot]

/-- The mass is close to the radial one. -/
theorem tot_near : ∃ C : ℝ, 0 ≤ C ∧ ∀ h, 0 ≤ h → h ≤ w.h₀/2 → ∀ y ∈ closedBall (0 : A.E) (w.r/2), |w.tot h y-∫ ζ : A.E, bell (‖ζ‖^2)| ≤ C*h := by
  obtain ⟨C, C0, hC⟩ := w.first
  have r0 := w.r0
  have h₀0 := w.h0
  refine ⟨C*volume.real (closedBall (0 : A.E) w.R), by positivity, fun h h0 hh y hy => ?_⟩
  have hh' : h ∈ Ioo (-w.h₀) w.h₀ := ⟨by linarith, by linarith⟩
  have hy' : y ∈ ball (0 : A.E) w.r := closedBall_subset_ball (by linarith) hy
  have i₁ := w.g_int hh' hy' (u := fun _ => (1 : ℝ)) continuous_const
  have i₂ := bell_int (W := A.E) (u := fun _ => (1 : ℝ)) continuous_const
  simp only [smul_eq_mul, mul_one] at i₁ i₂
  rw [tot, ← integral_sub i₁ i₂, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : A.E) w.R) fun ζ hζ => by
    rw [mem_closedBall_zero_iff, not_le] at hζ
    rw [w.zero h hh' y hy' ζ hζ.le, bell_off (w.hR.trans hζ.le), sub_zero], ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun ζ _ => hC h h0 hh y hy ζ).trans_eq (by ring)

theorem tot_pos : ∃ h₁, 0 < h₁ ∧ h₁ ≤ w.h₀/2 ∧ ∀ h, 0 ≤ h → h < h₁ → ∀ y ∈ closedBall (0 : A.E) (w.r/2), (∫ ζ : A.E, bell (‖ζ‖^2))/2 ≤ w.tot h y := by
  obtain ⟨C, C0, hC⟩ := w.tot_near
  have h₀0 := w.h0
  have m := bell_mass A.E
  set c := ∫ ζ : A.E, bell (‖ζ‖^2)
  refine ⟨min (w.h₀/2) (c/(2*(C+1))), by positivity, min_le_left _ _, fun h h0 hh y hy => ?_⟩
  have h1 := lt_min_iff.mp hh
  have h2 := (lt_div_iff₀ (by positivity)).mp h1.2
  have := (abs_le.mp (hC h h0 h1.1.le y hy)).1
  nlinarith

end Walk

variable (s) in
/-- The mass is positive for small widths. -/
theorem kmass_pos : ∃ h₁, 0 < h₁ ∧ ∀ h, 0 < h → h < h₁ → ∀ x, 0 < mass s h x := by
  refine uniform (A := A) (P := fun h x => 0 < mass s h x) (fun h g x hx => by rwa [mass_inv]) fun p => ?_
  obtain ⟨w⟩ := exists_walk s p
  obtain ⟨h₁, h₁0, hh₁, H⟩ := w.tot_pos
  have r0 := w.r0
  refine ⟨w.r/2, by positivity, h₁, h₁0, fun h h0 hh y hy => ?_⟩
  rw [w.mass_eq h0 (by linarith [w.h0]) (ball_subset_ball (by linarith) hy)]
  have := (half_pos (bell_mass A.E)).trans_le (H h h0.le hh y (ball_subset_closedBall hy))
  positivity

section Avg
variable {Y : Type} [MetricSpace Y]

omit [MeasurableSpace A.E] [BorelSpace A.E] in
theorem seen_bdd {U : X → Y} (hU : Cts s.net U) (x : X) : Bornology.IsBounded (U '' Seen s.net x) := by
  have e : U '' Seen s.net x ⊆ ⋃ i, ⋃ g ∈ (hit_finite (N := s.net) i x).toFinset, (fun z => U (g • s.net.c i z)) '' closedBall 0 3 := by
    rintro _ ⟨_, ⟨i, g, hg, z, hz, rfl⟩, rfl⟩
    simp only [mem_iUnion]
    exact ⟨i, g, (Set.Finite.mem_toFinset _).mpr hg, z, hz, rfl⟩
  refine Bornology.IsBounded.subset ?_ e
  refine Bornology.isBounded_iUnion.mpr fun i => (Bornology.isBounded_biUnion_finset _).mpr fun g _ => ?_
  exact ((isCompact_closedBall _ _).image_of_continuousOn ((hU i g).mono three_sub)).isBounded

/-- The average of a map for the kernel at a point. -/
def avg {h : ℝ} {x : X} (pos : 0 < mass s h x) {U : X → Y} (hU : Cts s.net U) : Avg Y where
  L f := (mass s h x)⁻¹*(heat s h).op (cur s) (fun x => f (U x)) x
  B := U '' Seen s.net x
  bdd := seen_bdd hU x
  add f g cf cg := by rw [(heat s h).op_add (cur s) (hU.comp _ cf) (hU.comp _ cg)]; ring
  mul c f _ := by rw [(heat s h).op_mul (cur s) c fun x => f (U x)]; ring
  mono f g cf cg le := mul_le_mul_of_nonneg_left ((heat s h).op_mono (cur s) (hU.comp _ cf) (hU.comp _ cg) fun y hy => le _ ⟨y, hy, rfl⟩)
    (inv_nonneg.mpr pos.le)
  one := inv_mul_cancel₀ pos.ne'
end Avg
end HarmonicMaps
