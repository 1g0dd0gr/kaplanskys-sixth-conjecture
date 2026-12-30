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
public import LeanK6.SphereIntegrality.HarmonicMaps.Bounce

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The local estimate of the fixed point -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open HMap (retr retr_in retr_norm retr_lip)
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.Net
open scoped ContDiff RealInnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {A : ClosedHermitianForm Γ X} {s : A.Scale} [MeasurableSpace A.E] [BorelSpace A.E]

namespace Walk
variable {p : X} (w : Walk s p)

omit [MeasurableSpace A.E] [BorelSpace A.E] in
theorem ratio {g t c m C C' h : ℝ} (m0 : 0 < m) (ht : m/2 ≤ t) (c0 : 0 ≤ c) (c1 : c ≤ 1) (h₁ : |g-c| ≤ C*h) (h₂ : |t-m| ≤ C'*h) :
    |g/t-c/m| ≤ (2/m*C+2/m^2*C')*h := by
  have t0 : 0 < t := by linarith
  have e : g/t-c/m = (g-c)/t+c*(m-t)/(t*m) := by field_simp; ring
  have i : t⁻¹ ≤ 2/m := by rw [inv_le_comm₀ t0 (by positivity), inv_div]; exact ht
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have a₁ : |(g-c)/t| ≤ 2/m*(C*h) := by
    rw [abs_div, abs_of_pos t0, div_eq_inv_mul]
    exact mul_le_mul i h₁ (abs_nonneg _) (by positivity)
  have a₂ : |c*(m-t)/(t*m)| ≤ 2/m^2*(C'*h) := by
    rw [abs_div, abs_mul, abs_of_nonneg c0, abs_of_pos (mul_pos t0 m0), div_eq_inv_mul, mul_inv, abs_sub_comm]
    calc t⁻¹*m⁻¹*(c*|t-m|) ≤ 2/m*m⁻¹*(1*(C'*h)) := by gcongr
      _ = _ := by field_simp
  linarith

/-- The densities are close to the radial one. -/
theorem q_near : ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ h₁ ≤ w.h₀/2 ∧ ∀ h, 0 ≤ h → h < h₁ → ∀ y ∈ closedBall (0 : A.E) (w.r/2), ∀ ζ,
    |w.q h y ζ-bell (‖ζ‖^2)/(∫ ζ : A.E, bell (‖ζ‖^2))| ≤ C*h := by
  obtain ⟨C, C0, hC⟩ := w.first
  obtain ⟨C', C'0, hC'⟩ := w.tot_near
  obtain ⟨h₁, h₁0, hh₁, H⟩ := w.tot_pos
  have m := bell_mass A.E
  refine ⟨2/(∫ ζ : A.E, bell (‖ζ‖^2))*C+2/(∫ ζ : A.E, bell (‖ζ‖^2))^2*C', h₁, by positivity, h₁0, hh₁, fun h h0 hh y hy ζ => ?_⟩
  exact ratio m (H h h0 hh y hy) (bell_nonneg _) (bell_le _) (hC h h0 (hh.le.trans hh₁) y hy ζ) (hC' h h0 (hh.le.trans hh₁) y hy)

theorem τ_lip : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ y ∈ closedBall (0 : A.E) (w.r/2), ∀ y' ∈ closedBall (0 : A.E) (w.r/2), ‖w.τ y-w.τ y'‖ ≤ C₀*‖y-y'‖ := by
  have r0 := w.r0
  have sub : closedBall (0 : A.E) (w.r/2) ⊆ ball 0 w.r := closedBall_subset_ball (by linarith)
  obtain ⟨C₀, h₀⟩ := (w.sτ.mono sub |>.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith (by norm_num) (convex_closedBall _ _) (isCompact_closedBall _ _)
  exact ⟨C₀, C₀.2, fun y hy y' hy' => by simpa only [dist_eq_norm] using h₀.dist_le_mul y hy y' hy'⟩

/-- The Lipschitz estimate above the width of the kernel. -/
theorem hold : ∃ K ρ h₁ : ℝ, 0 ≤ K ∧ 0 < ρ ∧ ρ ≤ w.r/4 ∧ 0 < h₁ ∧ ∀ h, 0 < h → h < h₁ → ∀ (Y : Type) [MetricSpace Y] [Hadamard Y] [ProperSpace Y]
    (u₀ U : X → Y), Next (s := s) h (h^3) u₀ U U → ∀ M : ℝ, 0 < M →
      (∀ y ∈ closedBall (0 : A.E) w.r, ∀ y' ∈ closedBall (0 : A.E) w.r, dist (U (A.c p y)) (U (A.c p y')) ≤ M) →
      (∀ y ∈ closedBall (0 : A.E) w.r, ∀ y' ∈ closedBall (0 : A.E) w.r, dist (u₀ (A.c p y)) (u₀ (A.c p y')) ≤ M) →
      ∀ y ∈ closedBall (0 : A.E) ρ, ∀ y' ∈ closedBall (0 : A.E) ρ, dist (U (A.c p y)) (U (A.c p y')) ≤ K*M*(‖y-y'‖+h) := by
  have r0 := w.r0
  have hR := w.hR
  have m := bell_mass A.E
  set m₀ := ∫ ζ : A.E, bell (‖ζ‖^2) with hm₀
  obtain ⟨C₁, h₁, C₁0, h₁0, hh₁, near⟩ := w.q_near
  obtain ⟨C₀, C₀0, lτ⟩ := w.τ_lip
  obtain ⟨C, c, h₂, C0, c0, h₂0, st⟩ := exists_steps (E := A.E) (R := w.R) (c₂ := m₀⁻¹) (C₁ := C₁) (by linarith) (by positivity) C₁0
    (p₀ := fun ζ => bell (‖ζ‖^2)/m₀) (bell_cont.comp (by fun_prop) |>.div_const _) (fun ζ ζ' e => by simp only [e])
    (fun ζ hζ => by rw [bell_one (by nlinarith [norm_nonneg ζ]), one_div]) (fun ζ hζ => by rw [bell_off (hR.trans hζ.le), zero_div])
    (by rw [integral_div]; exact div_self m.ne')
  obtain ⟨K, r, h₃, K0, rr, h₃0, H⟩ := reflect_bound (E := A.E) (R := w.R) (C₀ := C₀) (C := C) (c := c) (by linarith) C₀0 C0 c0
  set l := w.r/4 with hl
  have l0 : 0 < l := by positivity
  have l1 : l ≤ 1 := by linarith [w.r1]
  refine ⟨K/l, min l (l*r/2), min h₁ (min (l*h₂) (l*h₃)), by positivity, lt_min l0 (by positivity), min_le_left _ _,
    lt_min h₁0 (lt_min (by positivity) (by positivity)), fun h h0 hh Y _ _ _ u₀ U n M M0 oU ou z₀ hz₀ z hz => ?_⟩
  have g₁ : h < h₁ := hh.trans_le (min_le_left _ _)
  have g₂ : h/l < h₂ := by rw [div_lt_iff₀' l0]; exact hh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have g₃ : h/l < h₃ := by rw [div_lt_iff₀' l0]; exact hh.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hh₀ : h ≤ w.h₀/2 := g₁.le.trans hh₁
  have h'0 : 0 < h/l := by positivity
  have pos := n.1
  have hU := n.2.1
  have ε0 := n.2.2.1
  have hz₀' : ‖z₀‖ ≤ l := (mem_closedBall_zero_iff.mp hz₀).trans (min_le_left _ _)
  let e (x : A.E) : A.E := z₀+l • x
  have ce : Continuous e := by fun_prop
  have he {x : A.E} (hx : x ∈ closedBall (0 : A.E) 1) : e x ∈ closedBall (0 : A.E) (w.r/2) := by
    rw [mem_closedBall_zero_iff] at hx ⊢
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg l0.le]
    nlinarith
  have bb {y : A.E} (hy : y ∈ closedBall (0 : A.E) (w.r/2)) : y ∈ ball (0 : A.E) w.r := closedBall_subset_ball (by linarith) hy
  have cc {y : A.E} (hy : y ∈ closedBall (0 : A.E) (w.r/2)) : y ∈ closedBall (0 : A.E) w.r := closedBall_subset_closedBall (by linarith) hy
  let V (x : A.E) : Y := U (A.c p (retr w.r (e x)))
  have cV : Continuous V := by
    let _ := A.top
    have cr : Continuous (retr (E := A.E) w.r) := (LipschitzWith.of_dist_le_mul (K := 2) fun x y => by
      rw [dist_eq_norm, dist_eq_norm]; exact retr_lip r0 x y).continuous
    have cU : ContinuousOn (fun z : A.E => U (A.c p z)) (ball (0 : A.E) (A.r p)) := (cts_iff.mp hU).comp_continuousOn (A.cont p)
    exact cU.comp_continuous (cr.comp ce) fun x => w.in_ball (retr_norm r0 _)
  have eV {x : A.E} (hx : x ∈ closedBall (0 : A.E) 1) : V x = U (A.c p (e x)) := by
    simp only [V]
    rw [retr_in r0 ((mem_closedBall_zero_iff.mp (he hx)).trans (by linarith))]
  have inr (x : A.E) : retr w.r x ∈ closedBall (0 : A.E) w.r := mem_closedBall_zero_iff.mpr (retr_norm r0 _)
  have key := H (h/l) 0 (fun x => w.τ (e x)) (fun x => dense (w.q h (e x))) (fun x x' => M⁻¹*dist (V x) (V x')) 1 h'0 g₃.le le_rfl
    (st (h/l) (fun x => w.q h (e x)) (fun x => w.τ (e x)) (closedBall 0 1) h'0 g₂.le (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx x' hx' => ?_)
    (continuous_const.mul ((cV.comp continuous_fst).dist (cV.comp continuous_snd))) (fun x x' => by positivity)
    (fun x x' => by rw [inv_mul_le_iff₀ M0, mul_one]; exact oU _ (inr _) _ (inr _)) (fun x => by rw [dist_self, mul_zero])
    fun x hx x' hx' π pπ m₁ m₂ => ?_
  · have hx' : ‖l⁻¹ • (z-z₀)‖ = ‖z₀-z‖/l := by rw [norm_smul, norm_inv, Real.norm_of_nonneg l0.le, norm_sub_rev, inv_mul_eq_div]
    have d : ‖z₀-z‖ ≤ l*r := by
      have h₁ := (mem_closedBall_zero_iff.mp hz₀).trans (min_le_right _ _)
      have h₂ := (mem_closedBall_zero_iff.mp hz).trans (min_le_right _ _)
      linarith [norm_sub_le z₀ z]
    have k := key (l⁻¹ • (z-z₀)) (by rw [sub_zero, hx', div_le_iff₀' l0]; exact d)
    have e0 : V 0 = U (A.c p z₀) := by rw [eV (mem_closedBall_self (by norm_num))]; simp only [e, smul_zero, add_zero]
    have e1 : V (l⁻¹ • (z-z₀)) = U (A.c p z) := by
      simp only [V, e, smul_smul, mul_inv_cancel₀ l0.ne', one_smul, add_sub_cancel]
      rw [retr_in r0 ((mem_closedBall_zero_iff.mp hz).trans ((min_le_left _ _).trans (by linarith)))]
    rw [e0, e1, inv_mul_le_iff₀ M0, sub_zero, hx'] at k
    exact k.trans_eq (by field_simp)
  · have d := q_dens (w := w) pos h0 hh₀ (he hx)
    refine ⟨d.meas.measurable, d.nonneg, d.off, d.one, fun ζ => (near h h0.le g₁ _ (he hx) ζ).trans ?_⟩
    gcongr
    rw [le_div_iff₀ l0]; nlinarith
  · exact (near_one (w.near _ (bb (he hx)))).1
  · obtain ⟨-, T, hT, h₁, -⟩ := near_one (w.near _ (bb (he hx)))
    exact ⟨T, hT, h₁⟩
  · exact (near_one (w.near _ (bb (he hx)))).1
  · obtain ⟨-, T, hT, h₁, -⟩ := near_one (w.near _ (bb (he hx)))
    exact ⟨T, hT, h₁⟩
  · refine (lτ _ (he hx) _ (he hx')).trans (mul_le_mul_of_nonneg_left ?_ C₀0)
    have : e x-e x' = l • (x-x') := by simp only [e]; module
    rw [this, norm_smul, Real.norm_of_nonneg l0.le]
    nlinarith [norm_nonneg (x-x')]
  · have hx1 := closedBall_subset_closedBall (by norm_num : (1/2 : ℝ) ≤ 1) hx
    have hx1' := closedBall_subset_closedBall (by norm_num : (1/2 : ℝ) ≤ 1) hx'
    have k := step (w := w) n h0 hh₀ (he hx1) (he hx1') dist_cont dist_conv π m₁ m₂
    simp only [WithLp.toLp_fst, WithLp.toLp_snd] at k
    have ev (x ζ : A.E) : V (x+(h/l) • w.τ (e x) ζ) = w.see U h (e x) ζ := by
      have : e (x+(h/l) • w.τ (e x) ζ) = e x+h • w.τ (e x) ζ := by
        simp only [e, smul_add, smul_smul, mul_div_cancel₀ _ l0.ne', add_assoc]
      simp only [V, see, this]
    simp only [ev]
    rw [integral_const_mul, eV hx1, eV hx1']
    set I := ∫ ζ, dist (w.see U h (e x) ζ.1) (w.see U h (e x') ζ.2) ∂π
    have I0 : 0 ≤ I := integral_nonneg fun _ => dist_nonneg
    have o := ou (e x) (cc (he hx1)) (e x') (cc (he hx1'))
    have k' : dist (U (A.c p (e x))) (U (A.c p (e x'))) ≤ I+h^3*M := by nlinarith
    have h3 : h^3 ≤ (h/l)^3 := pow_le_pow_left₀ h0.le (by rw [le_div_iff₀ l0]; nlinarith) 3
    calc M⁻¹*dist (U (A.c p (e x))) (U (A.c p (e x'))) ≤ M⁻¹*(I+h^3*M) := by gcongr
      _ = M⁻¹*I+h^3 := by field_simp
      _ ≤ _ := by gcongr
end Walk
end HarmonicMaps
