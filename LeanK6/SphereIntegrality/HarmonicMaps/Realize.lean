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

public import LeanK6.SphereIntegrality.HarmonicMaps.Assemble

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The inequalities for the limit -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open HMap (retr retr_in retr_norm retr_lip)
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.Net
open scoped ContDiff RealInnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {A : ClosedHermitianForm Γ X} {s : A.Scale} [MeasurableSpace A.E] [BorelSpace A.E]
  {Y : Type} [MetricSpace Y] [Hadamard Y] [ProperSpace Y] [MulAction Γ Y] [IsIsometricSMul Γ Y] {u₀ : X → Y} {U : ℝ → X → Y} {F : Filter ℝ} {u : X → Y}

namespace Spot
variable {L : Lim s u₀ U F u} {p : X} (S : Spot L p)

theorem loc_see (h : ℝ) (y ζ : A.E) : S.loc (U h) (y+h • S.w.τ y ζ) = S.w.see (U h) h y ζ := rfl

/-- The inequality of Jensen in the chart. -/
theorem one_step (hu : Cts s.net u₀) {G : Y → ℝ} (hG : Test G) : ∃ C, 0 ≤ C ∧ ∀ᶠ h in F, ∀ y ∈ closedBall (0 : A.E) S.ρ,
    S.w.tot h y*G (S.loc (U h) y) ≤ (∫ ζ, S.w.g (h, y, ζ)*G (S.loc (U h) (y+h • S.w.τ y ζ)))+C*h^3 := by
  obtain ⟨B, B0, hB⟩ := test_bound hG
  obtain ⟨D, D0, hD⟩ := S.bounded hu
  obtain ⟨T, T0, hT⟩ := S.w.tot_near
  have m0 := bell_mass A.E
  set m₀ := ∫ ζ : A.E, bell (‖ζ‖^2)
  refine ⟨B*D*(m₀+T*S.w.h₀), by have := S.w.h0; positivity, ?_⟩
  filter_upwards [S.small, hD, L.sol] with h h₁ h₂ sol y hy
  obtain ⟨⟨pos, hU, ε0, ε1, hV⟩, -, -⟩ := sol
  have ρ0 := S.ρ0
  have r0 := S.w.r0
  have hy2 : y ∈ closedBall (0 : A.E) (2*S.ρ) := closedBall_subset_closedBall (by linarith) hy
  have hy3 := S.r_le hy2
  have t0 := Walk.tot_of_mass (w := S.w) pos h₁.1 h₁.2.1.le hy3
  have J := (hV (A.c p y)).jensen hG.cont hG.1
  change G _ ≤ (1-h^3)*(avg (pos (A.c p y)) hU).L G+h^3*G _ at J
  rw [Walk.law hU pos h₁.1 h₁.2.1.le hy3 hG.cont] at J
  have hh' : h ∈ Ioo (-S.w.h₀) S.w.h₀ := ⟨by linarith [h₁.1, S.w.h0], by linarith [h₁.2.1, S.w.h0]⟩
  have hy4 : y ∈ ball (0 : A.E) S.w.r := closedBall_subset_ball (by linarith) hy3
  have e : ∫ ζ, S.w.q h y ζ*G (S.w.see (U h) h y ζ) = (S.w.tot h y)⁻¹*∫ ζ, S.w.g (h, y, ζ)*G (S.w.see (U h) h y ζ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ζ => by simp only [Walk.q]; ring)
  rw [e] at J
  have cg := S.w.see_slice (h := h) hU hy3
  have i₁ := S.w.g_int hh' hy4 (u := fun ζ => G (S.w.see (U h) h y ζ)) (hG.cont.comp cg)
  have i₂ := S.w.g_int hh' hy4 (u := fun _ => G (u₀ (A.c p y))-B*D) continuous_const
  simp only [smul_eq_mul] at i₁ i₂
  have K : S.w.tot h y*(G (u₀ (A.c p y))-B*D) ≤ ∫ ζ, S.w.g (h, y, ζ)*G (S.w.see (U h) h y ζ) := by
    rw [Walk.tot, ← integral_mul_const]
    refine integral_mono i₂ i₁ fun ζ => ?_
    by_cases hζ : ‖ζ‖ ≤ S.w.R
    · refine mul_le_mul_of_nonneg_left ?_ (S.w.nonneg h hh' y hy4 ζ)
      have a := (le_abs_self _).trans (hB (u₀ (A.c p y)) (S.w.see (U h) h y ζ))
      have b := mul_le_mul_of_nonneg_left (h₂ y hy ζ hζ) B0
      linarith
    · simp only [S.w.zero h hh' y hy4 ζ (not_le.mp hζ).le, zero_mul, le_refl]
  have T1 : S.w.tot h y ≤ m₀+T*S.w.h₀ := by
    have a := (abs_le.mp (hT h h₁.1.le h₁.2.1.le y hy3)).2
    have b : T*h ≤ T*S.w.h₀ := by gcongr; exact hh'.2.le
    linarith
  rw [S.loc_eq _ hy2]
  simp only [loc_see]
  set I := ∫ ζ, S.w.g (h, y, ζ)*G (S.w.see (U h) h y ζ)
  set t := S.w.tot h y
  have J' := mul_le_mul_of_nonneg_left J t0.le
  have e' : t*((1-h^3)*(t⁻¹*I)+h^3*G (u₀ (A.c p y))) = (1-h^3)*I+h^3*(t*G (u₀ (A.c p y))) := by field_simp
  rw [e'] at J'
  have a₁ : t*G (u₀ (A.c p y))-I ≤ B*D*(m₀+T*S.w.h₀) := by
    have := mul_le_mul_of_nonneg_left T1 (mul_nonneg B0 D0)
    linarith
  have a₂ := mul_le_mul_of_nonneg_left a₁ ε0
  linarith

theorem sub (hu : Cts s.net u₀) {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ A.E) {G : Y → ℝ} (hG : Test G) :
    WeakSub volume b S.σ S.om (ball 0 S.ρ) fun x => G (S.v x) := by
  obtain ⟨B, B0, hB⟩ := test_bound hG
  obtain ⟨C, C0, hC⟩ := S.one_step hu hG
  refine (S.w.weak b (ρ := S.ρ) (by linarith [S.hρ, S.ρ0]) L.ne L.le (φ := fun h y => G (S.loc (U h) y)) (f := fun y => G (S.v y))
    (L.sol.mono fun h hh => hG.cont.comp (S.loc_cont hh.next.2.1)) (hG.cont.comp S.v_cont) (fun η η0 => ?_) C0 hC).swap
      (fun x hx => by rw [σ, S.retr_ball hx]) (fun x hx => by rw [om, S.retr_ball hx]) fun _ _ => rfl
  filter_upwards [S.lim_loc (η := η/(B+1)) (by positivity)] with h hh y hy
  have a := hh y hy
  rw [le_div_iff₀ (by positivity)] at a
  refine (hB _ _).trans ?_
  nlinarith [dist_nonneg (x := S.loc (U h) y) (y := S.v y)]

theorem swift : Swift F S.w.R S.ρ S.w.τ (S.w.q) (S.w.q_near.choose) := by
  obtain ⟨h₁, C0, h₁0, hh₁, near⟩ := S.w.q_near.choose_spec
  have r0 := S.w.r0
  have ρ0 := S.ρ0
  have b2 {x : A.E} (hx : x ∈ ball (0 : A.E) S.ρ) : x ∈ closedBall (0 : A.E) (S.w.r/2) :=
    S.r_le (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx))
  have sub : ball (0 : A.E) S.ρ ⊆ ball 0 S.w.r := ball_subset_ball (by linarith [S.hρ])
  refine ⟨L.ne, L.le, S.w.hR, C0, S.w.sτ.continuousOn.mono sub, fun y hy => (near_one (S.w.near y (sub hy))).1, ?_, ?_, fun ε ε0 => ?_⟩
  · filter_upwards [S.small, mass_ev L] with h a pos y hy using Walk.q_dens pos a.1 a.2.1.le (b2 hy)
  · filter_upwards [L.le (Ioo_mem_nhdsGT h₁0)] with h a y hy ζ using near h a.1.le a.2 y (b2 hy) ζ
  · obtain ⟨h₂, h₂0, -, H⟩ := S.w.mean_prob ε0
    filter_upwards [L.le (Ioo_mem_nhdsGT h₂0)] with h a y hy l using H h a.1 a.2 y (b2 hy) l

theorem pair_dist (a b c d : Y) : dist (WithLp.toLp 2 (a, b)) (WithLp.toLp 2 (c, d)) ≤ dist a c+dist b d := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [prod_sq]
  have := dist_nonneg (x := a) (y := c)
  have := dist_nonneg (x := b) (y := d)
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  nlinarith

theorem vis (hu : Cts s.net u₀) {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ A.E) {G : WithLp 2 (Y × Y) → ℝ} (hG : Test G) (P : A.E ≃ₗᵢ[ℝ] A.E)
    {x x' : A.E} (hx : x ∈ ball (0 : A.E) S.ρ) (hx' : x' ∈ ball (0 : A.E) S.ρ) :
    Vis (fun k => pr (S.σ x (b k)) (S.σ x' (P (b k)))) (fun z => G (WithLp.toLp 2 (S.v (one A.E z), S.v (two A.E z)))) (pr x x') := by
  obtain ⟨B, B0, hB⟩ := test_bound hG
  obtain ⟨D, D0, hD⟩ := S.bounded hu
  obtain ⟨m, m0, hm⟩ := exists_moment A.E
  have cp : Continuous fun z : Y × Y => WithLp.toLp 2 z := WithLp.prod_continuous_toLp 2 Y Y
  have key := contact m0 hm b S.swift (φ := fun h y y' => G (WithLp.toLp 2 (S.loc (U h) y, S.loc (U h) y')))
    (f := fun y y' => G (WithLp.toLp 2 (S.v y, S.v y'))) (L.sol.mono fun h hh => ?_) (fun η η0 => ?_) (C₃ := B*(2*D)) (by positivity) ?_ P hx hx'
  · simp only [σ, S.retr_ball hx, S.retr_ball hx']
    exact key
  · have c := S.loc_cont hh.next.2.1
    exact hG.cont.comp (cp.comp ((c.comp continuous_fst).prodMk (c.comp continuous_snd)))
  · filter_upwards [S.lim_loc (η := η/(2*(B+1))) (by positivity)] with h hh y hy y' hy'
    have a := hh y (ball_subset_closedBall hy)
    have a' := hh y' (ball_subset_closedBall hy')
    have k := pair_dist (S.loc (U h) y) (S.loc (U h) y') (S.v y) (S.v y')
    have e : (B+1)*(η/(2*(B+1))+η/(2*(B+1))) = η := by field_simp; ring
    refine (hB _ _).trans ?_
    calc _ ≤ (B+1)*(η/(2*(B+1))+η/(2*(B+1))) := by gcongr <;> linarith
      _ = η := e
  · filter_upwards [S.small, hD, L.sol] with h h₁ h₂ sol y hy y' hy' π pπ m₁ m₂
    have ρ0 := S.ρ0
    have n := sol.next
    have pos := n.1
    have hU := n.2.1
    have ε0 := n.2.2.1
    have mem {y : A.E} (hy : y ∈ ball (0 : A.E) S.ρ) : y ∈ closedBall (0 : A.E) (2*S.ρ) := closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy)
    have st := Walk.step (w := S.w) n h₁.1 h₁.2.1.le (S.r_le (mem hy)) (S.r_le (mem hy')) hG.cont hG.1 π m₁ m₂
    have s₁ := (Walk.q_dens (w := S.w) pos h₁.1 h₁.2.1.le (S.r_le (mem hy))).supp
    have s₂ := (Walk.q_dens (w := S.w) pos h₁.1 h₁.2.1.le (S.r_le (mem hy'))).supp
    rw [← m₁] at s₁
    rw [← m₂] at s₂
    have sup := (ae_of_ae_map measurable_fst.aemeasurable s₁).and (ae_of_ae_map measurable_snd.aemeasurable s₂)
    rw [S.loc_eq _ (mem hy), S.loc_eq _ (mem hy')]
    simp only [loc_see]
    set g₀ := G (WithLp.toLp 2 (u₀ (A.c p y), u₀ (A.c p y')))
    have c : Continuous fun ζ : A.E × A.E => G (WithLp.toLp 2 (S.w.see (U h) h y ζ.1, S.w.see (U h) h y' ζ.2)) :=
      hG.cont.comp (cp.comp (((S.w.see_slice hU (S.r_le (mem hy))).comp continuous_fst).prodMk ((S.w.see_slice hU (S.r_le (mem hy'))).comp continuous_snd)))
    have bd : ∀ᵐ ζ ∂π, |g₀-G (WithLp.toLp 2 (S.w.see (U h) h y ζ.1, S.w.see (U h) h y' ζ.2))| ≤ B*(2*D) := sup.mono fun ζ hζ => by
      refine (hB _ _).trans ?_
      gcongr
      have a := h₂ y (ball_subset_closedBall hy) ζ.1 hζ.1
      have a' := h₂ y' (ball_subset_closedBall hy') ζ.2 hζ.2
      have k := pair_dist (u₀ (A.c p y)) (u₀ (A.c p y')) (S.w.see (U h) h y ζ.1) (S.w.see (U h) h y' ζ.2)
      linarith
    have i : Integrable (fun ζ : A.E × A.E => G (WithLp.toLp 2 (S.w.see (U h) h y ζ.1, S.w.see (U h) h y' ζ.2))) π :=
      Integrable.of_bound c.aestronglyMeasurable (|g₀|+B*(2*D)) (bd.mono fun ζ hζ => by
        rw [Real.norm_eq_abs]
        have := abs_sub_abs_le_abs_sub (G (WithLp.toLp 2 (S.w.see (U h) h y ζ.1, S.w.see (U h) h y' ζ.2))) g₀
        rw [abs_sub_comm] at this
        linarith)
    have I : g₀-B*(2*D) ≤ ∫ ζ, G (WithLp.toLp 2 (S.w.see (U h) h y ζ.1, S.w.see (U h) h y' ζ.2)) ∂π := by
      have := integral_mono_ae (integrable_const (g₀-B*(2*D))) i (bd.mono fun ζ hζ => by linarith [(abs_le.mp hζ).2])
      rwa [integral_const, probReal_univ, one_smul] at this
    refine st.trans ?_
    have := mul_le_mul_of_nonneg_left I ε0
    linarith

/-- The limit is a harmonic map in the chart. -/
theorem hmap (hu : Cts s.net u₀) {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ A.E) : HMap volume b S.σ S.om S.ρ S.v where
  lip := ⟨2*S.K, by have := S.K0; positivity, S.v_lip⟩
  sub _ hG := S.sub hu b hG
  vis _ hG P _ hx _ hx' := S.vis hu b hG P hx hx'
end Spot

/-- The gradient of the limit is bounded. -/
theorem Lim.lip (L : Lim s u₀ U F u) : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ p, ∀ᶠ z in 𝓝 (0 : A.E), dist (u (A.c p z)) (u p) ≤ Λ*‖z‖ := by
  let S (p : X) : Spot L p := (L.spot p).some
  have bd (q : X) : ∃ M, 0 ≤ M ∧ ∀ z ∈ closedBall (0 : A.E) (S q).ρ, ‖cometric A q z‖ ≤ M := by
    have sub : closedBall (0 : A.E) (S q).ρ ⊆ ball 0 (A.r q) := fun y hy => (S q).w.in_ball (by
      rw [mem_closedBall_zero_iff] at hy; linarith [(S q).hρ, (S q).w.r0, (S q).ρ0])
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : A.E) (S q).ρ).exists_bound_of_continuousOn ((cometric_smooth A q).continuousOn.mono sub)
    exact ⟨|M|, abs_nonneg _, fun z hz => (hM z hz).trans (le_abs_self M)⟩
  choose M M0 hM using bd
  obtain ⟨T, hT⟩ := exists_centres (A := A) (fun q => (S q).ρ) (fun q => (S q).ρ0) fun q => by
    linarith [(S q).hρ, (S q).w.r0, (S q).ρ0, (S q).w.room]
  let c (q : X) : ℝ := (S q).K*(M q+2)
  have c0 (q : X) : 0 ≤ c q := by have := M0 q; have := (S q).K0; positivity
  refine ⟨∑ q ∈ T, c q, Finset.sum_nonneg fun q _ => c0 q, fun p => ?_⟩
  obtain ⟨g, q, hq, z₀, hz₀, e⟩ := hT p
  have inq {y : A.E} (hy : y ∈ closedBall (0 : A.E) (2*(S q).ρ)) : y ∈ ball (0 : A.E) (A.r q) := (S q).w.in_ball (by
    rw [mem_closedBall_zero_iff] at hy; linarith [(S q).hρ, (S q).w.r0])
  have le2 : ball (0 : A.E) (S q).ρ ⊆ closedBall 0 (2*(S q).ρ) := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [(S q).ρ0]))
  obtain ⟨φ, N, oN, N0, -, φ0, sφ, -, eφ, aφ⟩ := A.change q p g z₀ (inq (le2 hz₀)) 0 (mem_ball_self (A.pos p)) (by rw [A.centre]; exact e)
  have dφ : HasFDerivAt φ (fderiv ℂ φ 0) 0 := ((sφ.contDiffAt (oN.mem_nhds N0)).differentiableAt (by simp)).hasFDerivAt
  have nφ : ‖fderiv ℂ φ 0‖ ≤ M q+1 := by
    have a := aφ 0 N0
    rw [A.one, φ0] at a
    have ad : ‖ContinuousLinearMap.adjoint (fderiv ℂ φ 0)‖ ≤ M q+1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [M0 q]) fun v => ?_
      set w := ContinuousLinearMap.adjoint (fderiv ℂ φ 0) v with hw
      have b : ‖w‖^2 ≤ M q*‖v‖^2 := by
        have h₁ : cometric A q z₀ v = fderiv ℂ φ 0 w := by
          change A.a q z₀ v = _
          rw [a]; rfl
        have h₂ : ⟪cometric A q z₀ v, v⟫ = ‖w‖^2 := by
          rw [h₁, real_inner_def, ← ContinuousLinearMap.adjoint_inner_right, ← hw, inner_self_eq_norm_sq_to_K]
          norm_cast
        rw [← h₂]
        refine (real_inner_le_norm _ _).trans ?_
        have := (cometric A q z₀).le_of_opNorm_le (hM q z₀ (ball_subset_closedBall hz₀)) v
        nlinarith [norm_nonneg v]
      refine abs_le_of_sq_le_sq' (b.trans ?_) (by have := M0 q; positivity) |>.2
      rw [mul_pow]
      gcongr
      nlinarith [M0 q]
    rwa [LinearIsometryEquiv.norm_map] at ad
  have near : ∀ᶠ z in 𝓝 (0 : A.E), ‖φ z-z₀‖ ≤ (M q+2)*‖z‖ := by
    filter_upwards [dφ.isLittleO.def one_pos] with z hz
    rw [φ0, sub_zero, one_mul] at hz
    have a := (fderiv ℂ φ 0).le_of_opNorm_le nφ z
    have b := norm_add_le (φ z-z₀-fderiv ℂ φ 0 z) (fderiv ℂ φ 0 z)
    rw [sub_add_cancel] at b
    linarith
  have stay : ∀ᶠ z in 𝓝 (0 : A.E), φ z ∈ ball (0 : A.E) (S q).ρ := dφ.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [φ0]; exact hz₀))
  filter_upwards [near, stay, oN.mem_nhds N0] with z h₁ h₂ h₃
  have e₀ : u p = g • u (A.c q z₀) := by rw [← L.equi, ← e]
  rw [eφ z h₃, L.equi, e₀, dist_smul]
  have K0 := (S q).K0
  calc _ ≤ (S q).K*‖φ z-z₀‖ := (S q).lip _ (le2 h₂) _ (le2 hz₀)
    _ ≤ (S q).K*((M q+2)*‖z‖) := by gcongr
    _ = c q*‖z‖ := by simp only [c]; ring
    _ ≤ _ := by gcongr; exact Finset.single_le_sum (fun q _ => c0 q) hq
end HarmonicMaps
