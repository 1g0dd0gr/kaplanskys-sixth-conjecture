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

public import LeanK6.SphereIntegrality.HarmonicMaps.Maps
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Limits of harmonic maps

Harmonic maps on growing balls, with a common Lipschitz bound and operators
which converge to the flat Laplacian, have a harmonic limit (`HMap.limit`). -/
noncomputable section
namespace HarmonicMaps
open MeasureTheory Filter Topology Metric Set Module Hadamard
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped RealInnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {κ : Type} [Fintype κ] (b : OrthonormalBasis κ ℝ E)

/-- Integrals over a compact set converge if the functions converge continuously. -/
theorem integral_limit {l : Filter ℕ} {g : ℕ → E → ℝ} {f : E → ℝ} {M : ℝ} (cg : ∀ i, Continuous (g i)) (cf : Continuous f)
    (sg : ∀ i z, M < ‖z‖ → g i z = 0) (sf : ∀ z, M < ‖z‖ → f z = 0)
    (h : ∀ x, Tendsto (fun q : ℕ × E => g q.1 q.2) (l ×ˢ 𝓝 x) (𝓝 (f x))) :
    Tendsto (fun i => ∫ z, g i z ∂μ) l (𝓝 (∫ z, f z ∂μ)) := by
  have K := isCompact_closedBall (0 : E) M
  have u : TendstoUniformlyOn g f l (closedBall 0 M) := by
    refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact K).mp
      (tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun x _ => ?_)
    have m : l ×ˢ 𝓝[closedBall 0 M] x ≤ l ×ˢ 𝓝 x := prod_mono_right _ nhdsWithin_le_nhds
    have a : Tendsto (fun q : ℕ × E => f q.2) (l ×ˢ 𝓝 x) (𝓝 (f x)) := cf.continuousAt.tendsto.comp tendsto_snd
    exact ((a.prodMk_nhds (h x)).mono_left m).mono_right (nhds_le_uniformity _)
  have out {p : E → ℝ} (hp : ∀ z, M < ‖z‖ → p z = 0) : ∫ z, p z ∂μ = ∫ z in closedBall 0 M, p z ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => hp z (by simpa using hz)).symm
  have int {p : E → ℝ} (cp : Continuous p) : IntegrableOn p (closedBall 0 M) μ := cp.continuousOn.integrableOn_compact K
  let m := μ.real (closedBall (0 : E) M)
  have m0 : 0 ≤ m := measureReal_nonneg
  refine Metric.tendsto_nhds.mpr fun ε ε0 => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp u (ε/(m+1)) (by positivity)] with i hi
  rw [out (sg i), out sf, dist_eq_norm, ← integral_sub (int (cg i)) (int cf)]
  refine (norm_setIntegral_le_of_norm_le_const (C := ε/(m+1)) K.measure_lt_top fun z hz => ?_).trans_lt ?_
  · rw [← dist_eq_norm, dist_comm]; exact (hi z hz).le
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (lt_add_one _) ε0

theorem apply_limit {G H I : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {l : Filter I} {f : I → G →L[ℝ] H} {g : I → G} {L : G →L[ℝ] H} {x : G} (h : Tendsto f l (𝓝 L))
    (h' : Tendsto g l (𝓝 x)) : Tendsto (fun q => f q (g q)) l (𝓝 (L x)) :=
  ((continuous_fst.clm_apply continuous_snd : Continuous fun q : (G →L[ℝ] H) × G => q.1 q.2).continuousAt
    (x := (L, x))).tendsto.comp (h.prodMk_nhds h')

variable {Y : Type*} [MetricSpace Y] [Hadamard Y] [ProperSpace Y]

/-- The limit of harmonic maps. -/
theorem HMap.limit {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop) {v : ℕ → E → Y} {σ : ℕ → E → E →L[ℝ] E}
    {w : ℕ → E → ℝ} {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (h : ∀ i, HMap μ b (σ i) (w i) (R i) (v i)) {Λ : ℝ}
    (Λ0 : 0 ≤ Λ) (lip : ∀ M, ∀ ε > 0, ∀ᶠ i in atTop, ∀ x ∈ ball (0 : E) M, ∀ x' ∈ ball (0 : E) M,
      dist (v i x) (v i x') ≤ (Λ+ε)*‖x-x'‖) (cσ : ∀ i, Continuous (σ i)) (cw : ∀ i, Continuous (w i))
    (hσ : ∀ M, ∀ ε > 0, ∀ᶠ i in atTop, ∀ x ∈ ball (0 : E) M, ‖σ i x-1‖ ≤ ε)
    (hw : ∀ M, ∀ ε > 0, ∀ᶠ i in atTop, ∀ x ∈ ball (0 : E) M, |w i x-1| ≤ ε) {p : Y} {A : ℝ}
    (base : ∀ i, dist (v i 0) p ≤ A) :
    ∃ v' : E → Y, (∀ x, Tendsto (fun q : ℕ × E => v q.1 q.2) (↑l ×ˢ 𝓝 x) (𝓝 (v' x))) ∧
      (∀ x x', dist (v' x) (v' x') ≤ Λ*‖x-x'‖) ∧ ∀ R', HMap μ b (fun _ => 1) (fun _ => 1) R' v' := by
  -- the pointwise limit
  have ex (x : E) : ∃ y, Tendsto (fun i => v i x) l (𝓝 y) := by
    have ev : ∀ᶠ i in (l : Filter ℕ), v i x ∈ closedBall p (A+(Λ+1)*‖x‖) := by
      filter_upwards [hl (lip (‖x‖+1) 1 one_pos)] with i hi
      have := hi x (by simp) 0 (by simp; positivity)
      rw [sub_zero] at this
      exact (dist_triangle _ (v i 0) _).trans (by linarith [base i])
    obtain ⟨y, -, hy⟩ := (isCompact_closedBall p (A+(Λ+1)*‖x‖)).ultrafilter_le_nhds (l.map fun i => v i x)
      (le_principal_iff.mpr ev)
    exact ⟨y, hy⟩
  choose v' hv using ex
  have cont (x : E) : Tendsto (fun q : ℕ × E => v q.1 q.2) (↑l ×ˢ 𝓝 x) (𝓝 (v' x)) := by
    refine Metric.tendsto_nhds.mpr fun ε ε0 => ?_
    have a₁ := Metric.tendsto_nhds.mp (hv x) (ε/2) (half_pos ε0)
    have a₂ := (lip (‖x‖+1) 1 one_pos).filter_mono hl
    have a₃ : ∀ᶠ z in 𝓝 x, dist z x < min 1 (ε/(2*(Λ+1))) := ball_mem_nhds x (lt_min one_pos (by positivity))
    filter_upwards [(a₁.and a₂).prod_mk a₃] with q hq
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hq
    have n : ‖q.2-x‖ < min 1 (ε/(2*(Λ+1))) := by rwa [← dist_eq_norm]
    have mem : q.2 ∈ ball (0 : E) (‖x‖+1) := by
      rw [mem_ball_zero_iff]
      have := norm_add_le x (q.2-x)
      rw [add_sub_cancel] at this
      linarith [n.trans_le (min_le_left _ _)]
    have := h₂ _ mem x (by simp)
    have k := mul_lt_mul_of_pos_left (n.trans_le (min_le_right _ _)) (by positivity : 0 < Λ+1)
    have e : (Λ+1)*(ε/(2*(Λ+1))) = ε/2 := by field_simp
    linarith [dist_triangle (v q.1 q.2) (v q.1 x) (v' x)]
  have lip' (x x' : E) : dist (v' x) (v' x') ≤ Λ*‖x-x'‖ := by
    refine le_of_forall_pos_le_add fun ε ε0 => ?_
    have t := (hv x).dist (hv x')
    have e := (lip (max ‖x‖ ‖x'‖+1) (ε/(‖x-x'‖+1)) (by positivity)).filter_mono hl
    refine le_of_tendsto t (e.mono fun i hi => (hi x ?_ x' ?_).trans ?_)
    · rw [mem_ball_zero_iff]; linarith [le_max_left ‖x‖ ‖x'‖]
    · rw [mem_ball_zero_iff]; linarith [le_max_right ‖x‖ ‖x'‖]
    · rw [add_mul, div_mul_eq_mul_div]
      gcongr
      rw [div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (x-x')]
  have cv' : Continuous v' := (LipschitzWith.of_dist_le_mul (K := ⟨Λ, Λ0⟩) fun x y => by
    rw [dist_eq_norm]; exact lip' x y).continuous
  have tσ (x : E) : Tendsto (fun q : ℕ × E => σ q.1 q.2) (↑l ×ˢ 𝓝 x) (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε ε0 => ?_
    filter_upwards [((hσ (‖x‖+1) (ε/2) (half_pos ε0)).filter_mono hl).prod_mk
      (isOpen_ball.mem_nhds (by simp : x ∈ ball (0 : E) (‖x‖+1)))] with q hq
    rw [dist_eq_norm]
    linarith [hq.1 q.2 hq.2]
  have tw (x : E) : Tendsto (fun q : ℕ × E => w q.1 q.2) (↑l ×ˢ 𝓝 x) (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε ε0 => ?_
    filter_upwards [((hw (‖x‖+1) (ε/2) (half_pos ε0)).filter_mono hl).prod_mk
      (isOpen_ball.mem_nhds (by simp : x ∈ ball (0 : E) (‖x‖+1)))] with q hq
    rw [Real.dist_eq]
    linarith [hq.1 q.2 hq.2]
  refine ⟨v', cont, lip', fun R' => ⟨⟨Λ, Λ0, lip'⟩, fun F hF ψ s c t pos => ?_, fun F hF P x hx x' hx' => ?_⟩⟩
  · -- the weak inequality
    obtain ⟨conv, B, hB⟩ := hF
    have cF : Continuous F := (LipschitzWith.of_dist_le_mul (K := Real.toNNReal B) fun x y => by
      rw [Real.dist_eq]
      exact (hB x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal B) dist_nonneg)).continuous
    have ch : Continuous (hess ψ) := (s.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
    have sup (z : E) (hz : |R'| < ‖z‖) : hess ψ z = 0 := hess_zero fun mem => by
      have := mem_ball_zero_iff.mp (t mem)
      linarith [le_abs_self R']
    have lim := integral_limit μ (l := l) (M := |R'|)
      (g := fun i z => F (v i z)*((∑ k, hess ψ z (σ i z (b k)) (σ i z (b k)))*w i z))
      (f := fun z => F (v' z)*((∑ k, hess ψ z ((1 : E →L[ℝ] E) (b k)) ((1 : E →L[ℝ] E) (b k)))*1)) (fun i => ?_) ?_
      (fun i z hz => by simp [sup z hz]) (fun z hz => by simp [sup z hz]) fun x => ?_
    · refine ge_of_tendsto lim (Filter.Eventually.filter_mono hl ?_)
      filter_upwards [hR.eventually_ge_atTop R'] with i hi
      exact (h i).sub F ⟨conv, B, hB⟩ ψ s c (t.trans (ball_subset_ball hi)) pos
    · have q (k : κ) : Continuous fun z => σ i z (b k) := (cσ i).clm_apply continuous_const
      exact (cF.comp (h i).cont).mul ((continuous_finsetSum _ fun k _ => (ch.clm_apply (q k)).clm_apply (q k)).mul (cw i))
    · exact (cF.comp cv').mul ((continuous_finsetSum _ fun k _ =>
        (ch.clm_apply continuous_const).clm_apply continuous_const).mul continuous_const)
    · have q (k : κ) : Tendsto (fun q : ℕ × E => σ q.1 q.2 (b k)) (↑l ×ˢ 𝓝 x) (𝓝 ((1 : E →L[ℝ] E) (b k))) :=
        apply_limit (tσ x) tendsto_const_nhds
      have a : Tendsto (fun q : ℕ × E => hess ψ q.2) (↑l ×ˢ 𝓝 x) (𝓝 (hess ψ x)) := ch.continuousAt.tendsto.comp tendsto_snd
      exact ((cF.continuousAt.tendsto.comp (cont x))).mul
        ((tendsto_finsetSum _ fun k _ => apply_limit (apply_limit a (q k)) (q k)).mul (tw x))
  · -- the inequality for pairs
    obtain ⟨conv, B, hB⟩ := hF
    have cF : Continuous F := (LipschitzWith.of_dist_le_mul (K := Real.toNNReal B) fun x y => by
      rw [Real.dist_eq]
      exact (hB x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal B) dist_nonneg)).continuous
    have cp : Continuous (WithLp.toLp 2 : Y × Y → WithLp 2 (Y × Y)) := WithLp.prod_continuous_toLp 2 Y Y
    have cp' : Continuous (WithLp.toLp 2 : E × E → WithLp 2 (E × E)) := WithLp.prod_continuous_toLp 2 E E
    let G (i : ℕ) (z : WithLp 2 (E × E)) : ℝ := F (WithLp.toLp 2 (v i (one E z), v i (two E z)))
    have tG (y : WithLp 2 (E × E)) : Tendsto (fun q : WithLp 2 (E × E) × ℕ => G q.2 q.1) (𝓝 y ×ˢ ↑l)
        (𝓝 (F (WithLp.toLp 2 (v' (one E y), v' (two E y))))) := by
      refine (cF.comp cp).continuousAt.tendsto.comp (Tendsto.prodMk_nhds ?_ ?_)
      · exact (cont (one E y)).comp (tendsto_snd.prodMk ((one E).continuous.continuousAt.tendsto.comp tendsto_fst))
      · exact (cont (two E y)).comp (tendsto_snd.prodMk ((two E).continuous.continuousAt.tendsto.comp tendsto_fst))
    refine Vis.limit (l := l) (s := 1) (f := G)
      (ξ := fun i z k => pr (σ i (one E z) (b k)) (σ i (two E z) (P (b k)))) one_pos (.of_forall fun i => ?_)
      (fun y _ δ δ0 => ?_) (fun δ δ0 r r0 => ?_) (fun ε ε0 => ?_) ?_
    · exact (cF.comp (cp.comp (((h i).cont.comp (one E).continuous).prodMk ((h i).cont.comp (two E).continuous)))).continuousOn
    · filter_upwards [(tG y).eventually (gt_mem_nhds (lt_add_of_pos_right _ δ0))] with q hq using hq.le
    · refine Eventually.frequently ?_
      have : Tendsto (fun i => G i (pr x x')) l (𝓝 (F (WithLp.toLp 2 (v' (one E (pr x x')), v' (two E (pr x x')))))) :=
        (tG _).comp ((tendsto_const_nhds (x := pr x x')).prodMk tendsto_id)
      filter_upwards [this.eventually (lt_mem_nhds (sub_lt_self _ δ0))] with i hi
      exact ⟨pr x x', mem_ball_self r0, hi.le⟩
    · have a (k : κ) : Tendsto (fun q : ℕ × WithLp 2 (E × E) => pr (σ q.1 (one E q.2) (b k)) (σ q.1 (two E q.2) (P (b k))))
          (↑l ×ˢ 𝓝 (pr x x')) (𝓝 (pr ((1 : E →L[ℝ] E) (b k)) ((1 : E →L[ℝ] E) (P (b k))))) := by
        refine cp'.continuousAt.tendsto.comp (Tendsto.prodMk_nhds ?_ ?_)
        · refine apply_limit ((tσ (one E (pr x x'))).comp (tendsto_fst.prodMk ?_)) tendsto_const_nhds
          exact (one E).continuous.continuousAt.tendsto.comp tendsto_snd
        · refine apply_limit ((tσ (two E (pr x x'))).comp (tendsto_fst.prodMk ?_)) tendsto_const_nhds
          exact (two E).continuous.continuousAt.tendsto.comp tendsto_snd
      have b₁ := eventually_all.mpr fun k => Metric.tendsto_nhds.mp (a k) ε ε0
      obtain ⟨p₁, h₁, p₂, h₂, hp⟩ := eventually_prod_iff.mp b₁
      obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff_ball.mp h₂
      refine ⟨r, r0, h₁.mono fun i hi y hy k => ?_⟩
      have := hp hi (hr y hy) k
      rw [dist_eq_norm] at this
      exact this.le
    · refine Filter.Eventually.filter_mono hl ?_
      filter_upwards [hR.eventually_ge_atTop (|R'|+1)] with i hi y hy
      have n := norm_sub_norm_le y (pr x x')
      rw [mem_ball_iff_norm] at hy
      have o₁ : one E y ∈ ball (0 : E) (R i) := by
        rw [mem_ball_zero_iff] at hx ⊢
        have := one_le (y-pr x x')
        rw [map_sub, one_pr] at this
        have := norm_sub_norm_le (one E y) x
        linarith [le_abs_self R']
      have o₂ : two E y ∈ ball (0 : E) (R i) := by
        rw [mem_ball_zero_iff] at hx' ⊢
        have := two_le (y-pr x x')
        rw [map_sub, two_pr] at this
        have := norm_sub_norm_le (two E y) x'
        linarith [le_abs_self R']
      exact (h i).vis F ⟨conv, B, hB⟩ P _ o₁ _ o₂

end HarmonicMaps
