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

public import LeanK6.SphereIntegrality.HarmonicMaps.Walk
public import LeanK6.SphereIntegrality.HarmonicMaps.Moment
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The kernel has no drift of first order -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.Net
open scoped ContDiff RealInnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {A : ClosedHermitianForm Γ X} {s : A.Scale} [MeasurableSpace A.E] [BorelSpace A.E] {p : X} (w : Walk s p)

namespace Walk

/-- The domain. -/
def dom : Set (ℝ × A.E × A.E) := Ioo (-w.h₀) w.h₀ ×ˢ ball 0 w.r ×ˢ univ

theorem dom_open : IsOpen w.dom := isOpen_Ioo.prod (isOpen_ball.prod isOpen_univ)

/-- The first order term in the width. -/
def g₁ (x : ℝ × A.E × A.E) : ℝ := ∫ t in (0 : ℝ)..1, fderiv ℝ w.g (t*x.1, x.2.1, x.2.2) (1, 0, 0)

theorem shrink {x : ℝ × A.E × A.E} (hx : x ∈ w.dom) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t*x.1, x.2.1, x.2.2) ∈ w.dom := by
  refine ⟨abs_lt.mp ?_, hx.2⟩
  have := abs_lt.mpr hx.1
  rw [abs_mul, abs_of_nonneg ht.1]
  nlinarith [ht.1, ht.2, abs_nonneg x.1]

theorem g₁_smooth : ContDiffOn ℝ ∞ w.g₁ w.dom := by
  refine ContDiffOn.parametric_intervalIntegral (n := ⊤) w.dom_open
    (f := fun (x : ℝ × A.E × A.E) (t : ℝ) => fderiv ℝ w.g (t*x.1, x.2.1, x.2.2) (1, 0, 0)) ?_
  refine ContDiffOn.clm_apply ?_ contDiffOn_const
  refine (w.smooth.fderiv_of_isOpen w.dom_open (m := ∞) (by simp)).comp (by fun_prop) ?_
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  rw [uIcc_of_le zero_le_one] at ht
  exact w.shrink hx ht

theorem g_eq {h : ℝ} (hh : h ∈ Ioo (-w.h₀) w.h₀) {y : A.E} (hy : y ∈ ball (0 : A.E) w.r) (ζ : A.E) :
    w.g (h, y, ζ) = bell (‖ζ‖^2)+h*w.g₁ (h, y, ζ) := by
  have hx : (h, y, ζ) ∈ w.dom := ⟨hh, hy, mem_univ _⟩
  have d (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt (fun t : ℝ => w.g (t*h, y, ζ)) (h*fderiv ℝ w.g (t*h, y, ζ) (1, 0, 0)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have d₁ : HasDerivAt (fun t : ℝ => ((t*h, y, ζ) : ℝ × A.E × A.E)) (h, 0, 0) t := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const t (y, ζ))
      simpa using (hasDerivAt_id t).mul_const h
    have d₂ := ((w.smooth.contDiffAt (w.dom_open.mem_nhds (w.shrink hx ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t d₁
    have e : ((h, 0, 0) : ℝ × A.E × A.E) = h • (1, 0, 0) := by simp
    rwa [e, map_smul, smul_eq_mul] at d₂
  have c : ContinuousOn (fun t : ℝ => h*fderiv ℝ w.g (t*h, y, ζ) (1, 0, 0)) (uIcc 0 1) := by
    refine continuousOn_const.mul (ContinuousOn.clm_apply ?_ continuousOn_const)
    refine (w.smooth.continuousOn_fderiv_of_isOpen w.dom_open (by simp)).comp (by fun_prop) fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact w.shrink hx ht
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at this
  have z := w.centre y hy ζ
  simp only [one_mul, zero_mul, z] at this
  rw [g₁, this]; ring

/-- The kernel is radial up to the width. -/
theorem first : ∃ C : ℝ, 0 ≤ C ∧ ∀ h, 0 ≤ h → h ≤ w.h₀/2 → ∀ y ∈ closedBall (0 : A.E) (w.r/2), ∀ ζ, |w.g (h, y, ζ)-bell (‖ζ‖^2)| ≤ C*h := by
  have h0 := w.h0
  have r0 := w.r0
  have sub : Icc 0 (w.h₀/2) ×ˢ closedBall (0 : A.E) (w.r/2) ×ˢ closedBall (0 : A.E) w.R ⊆ w.dom :=
    prod_mono (fun h hh => ⟨by linarith [hh.1], by linarith [hh.2]⟩) (prod_mono (closedBall_subset_ball (by linarith)) (subset_univ _))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod ((isCompact_closedBall (0 : A.E) (w.r/2)).prod (isCompact_closedBall (0 : A.E) w.R))).exists_bound_of_continuousOn
    (w.g₁_smooth.continuousOn.mono sub)
  refine ⟨max C 0, le_max_right _ _, fun h h0' hh y hy ζ => ?_⟩
  have hh' : h ∈ Ioo (-w.h₀) w.h₀ := ⟨by linarith, by linarith⟩
  have hy' : y ∈ ball (0 : A.E) w.r := closedBall_subset_ball (by linarith) hy
  by_cases hζ : ‖ζ‖ ≤ w.R
  · rw [w.g_eq hh' hy', add_sub_cancel_left, abs_mul, abs_of_nonneg h0', mul_comm]
    gcongr
    exact (hC (h, y, ζ) ⟨⟨h0', hh⟩, hy, mem_closedBall_zero_iff.mpr hζ⟩).trans (le_max_left _ _)
  · rw [w.zero h hh' y hy' ζ (not_le.mp hζ).le, bell_off (w.hR.trans (not_le.mp hζ).le), sub_zero, abs_zero]
    positivity

/-- The drift. -/
def drift (x : ℝ × A.E) : A.E := ∫ ζ in closedBall (0 : A.E) w.R, w.g₁ (x.1, x.2, ζ) • ζ

theorem drift_smooth : ContDiffOn ℝ ∞ w.drift (Ioo (-w.h₀) w.h₀ ×ˢ ball 0 w.r) := by
  refine ContDiffOn.parametric_integral (n := ⊤) (isOpen_Ioo.prod isOpen_ball) (isCompact_closedBall (0 : A.E) w.R) subset_rfl
    (f := fun (x : ℝ × A.E) (ζ : A.E) => w.g₁ (x.1, x.2, ζ) • ζ) ?_ measure_closedBall_lt_top.ne
  have c : ContDiffOn ℝ ∞ (fun x : (ℝ × A.E) × A.E => w.g₁ (x.1.1, x.1.2, x.2)) ((Ioo (-w.h₀) w.h₀ ×ˢ ball 0 w.r) ×ˢ closedBall 0 w.R) :=
    w.g₁_smooth.comp (by fun_prop) fun x hx => ⟨hx.1.1, hx.1.2, mem_univ _⟩
  exact c.smul contDiff_snd.contDiffOn

theorem g_int {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {h : ℝ} (hh : h ∈ Ioo (-w.h₀) w.h₀) {y : A.E} (hy : y ∈ ball (0 : A.E) w.r) {u : A.E → V} (cu : Continuous u) :
    Integrable fun ζ => w.g (h, y, ζ) • u ζ := by
  have c : Continuous fun ζ => w.g (h, y, ζ) :=
    continuousOn_univ.mp (w.smooth.continuousOn.comp (by fun_prop) fun ζ _ => ⟨hh, hy, mem_univ ζ⟩)
  refine (c.smul cu).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : A.E) w.R) fun ζ hζ => ?_)
  rw [mem_closedBall_zero_iff, not_le] at hζ
  change w.g (h, y, ζ) • u ζ = 0
  rw [w.zero h hh y hy ζ hζ.le, zero_smul]

theorem drift_eq {h : ℝ} (hh : h ∈ Ioo (-w.h₀) w.h₀) {y : A.E} (hy : y ∈ ball (0 : A.E) w.r) :
    ∫ ζ, w.g (h, y, ζ) • ζ = h • w.drift (h, y) := by
  have i₁ := w.g_int hh hy continuous_id
  have i₂ := bell_int (W := A.E) continuous_id
  have z : ∫ ζ : A.E, bell (‖ζ‖^2) • ζ = 0 := bell_odd (u := fun ζ => ζ) fun _ => rfl
  simp only [id] at i₁ i₂
  rw [← sub_zero (∫ ζ, w.g (h, y, ζ) • ζ), ← z, ← integral_sub i₁ i₂, drift, ← integral_smul]
  refine ((setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ => ?_).symm.trans (integral_congr_ae (.of_forall fun ζ => ?_)))
  · rw [mem_closedBall_zero_iff, not_le] at hζ
    rw [w.zero h hh y hy ζ hζ.le, bell_off (w.hR.trans hζ.le), sub_self]
  · beta_reduce
    rw [w.g_eq hh hy, smul_smul]; module

/-- The second order form at width zero. -/
theorem flux {m : ℝ} (hm : ∀ a c : A.E, ∫ ζ : A.E, bell (‖ζ‖^2)*(⟪ζ, a⟫*⟪ζ, c⟫) = m*⟪a, c⟫) (e : A.E) {y : A.E} (hy : y ∈ ball (0 : A.E) w.r) (l : A.E →L[ℝ] ℝ) :
    ∫ ζ, bell (‖ζ‖^2)*(l (w.τ y ζ)*⟪w.τ y ζ, e⟫) = m*l (cometric A p y e) := by
  have adj (a b : A.E) : ⟪w.τ y a, b⟫ = ⟪a, w.τ y b⟫ := by
    conv_lhs => rw [← w.sa y hy]
    rw [ContinuousLinearMap.adjoint_inner_left]
  have h := congrArg (fun v => l (w.τ y v)) (bell_second hm (w.τ y e))
  have c := (l.comp (w.τ y)).integral_comp_comm (bell_int (W := A.E) (u := fun ζ => ⟪ζ, w.τ y e⟫ • ζ) (by fun_prop))
  beta_reduce at h
  change ∫ ζ : A.E, l (w.τ y (bell (‖ζ‖^2) • ⟪ζ, w.τ y e⟫ • ζ)) = l (w.τ y _) at c
  rw [← c] at h
  have q : w.τ y (w.τ y e) = cometric A p y e := congrArg (fun T : A.E →L[ℝ] A.E => T e) (w.sq y hy)
  rw [map_smul, map_smul, q, smul_eq_mul] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  beta_reduce
  rw [adj, map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

/-- The density in the chart. -/
def wt (_ : Walk s p) (y : A.E) : ℝ := dens (cometric A p y)

theorem wt_smooth : ContDiffOn ℝ ∞ w.wt (ball 0 w.r) := fun y hy => by
  have r0 := w.r0
  have hy' : y ∈ ball (0 : A.E) (A.r p) := ball_subset_ball (by linarith [w.room]) hy
  exact ((dens_smooth (cometric_det A p hy')).comp y ((cometric_smooth A p).contDiffAt (isOpen_ball.mem_nhds hy'))).contDiffWithinAt

/-- The divergence theorem for a constant form. -/
theorem by_parts {φ : A.E → ℝ} (sφ : ContDiff ℝ ∞ φ) (sub : tsupport φ ⊆ ball 0 w.r) (e : A.E) :
    ∫ y in ball (0 : A.E) w.r, w.wt y*fderiv ℝ φ y (cometric A p y e) = 0 := by
  have r0 := w.r0
  have br : ball (0 : A.E) w.r ⊆ ball 0 (A.r p) := ball_subset_ball (by linarith [w.room])
  let Z (y : A.E) : A.E := current (cometric A p y) (innerSL ℝ e)
  have eZ (y : A.E) : Z y = w.wt y • cometric A p y e := by
    have : sharp A.E (innerSL ℝ e) = e := ext_inner_right ℝ fun v => sharp_inner _ v
    simp only [Z, current, this, wt]
  have sZ : ContDiffOn ℝ ∞ Z (ball 0 w.r) := (current_smooth A p _).mono br
  have off (y : A.E) (hy : y ∉ tsupport φ) : φ =ᶠ[𝓝 y] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hy
  have bZ : Bump fun y => φ y • Z y := by
    refine ⟨contDiff_iff_contDiffAt.mpr fun y => ?_, fun y hy => ?_⟩
    · by_cases hy : y ∈ tsupport φ
      · exact sφ.contDiffAt.smul (sZ.contDiffAt (isOpen_ball.mem_nhds (sub hy)))
      · refine (contDiffAt_const (c := (0 : A.E))).congr_of_eventuallyEq ?_
        filter_upwards [off y hy] with z hz
        rw [hz, zero_smul]
    · have : y ∉ tsupport φ := fun h => hy (closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall (ball_subset_ball w.r1 (sub h))))
      beta_reduce
      rw [(off y this).self_of_nhds, zero_smul]
  have h := bZ.divergence
  have h' := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := ball (0 : A.E) w.r) (f := fun y => trL A.E (fderiv ℝ (fun y => φ y • Z y) y)) ?_
  · rw [← h, ← h']
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    have dZ := ((sZ.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have dφ := (sφ.contDiffAt.differentiableAt (x := y) (by simp)).hasFDerivAt
    beta_reduce
    have fd : fderiv ℝ (fun y => φ y • Z y) y = _ := (dφ.smul dZ).fderiv
    rw [fd, map_add, map_smul, coclosed A p (br hy), trL_rank, eZ, map_smul]
    simp
  · intro y hy
    have : (fun y => φ y • Z y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [off y fun h => hy (sub h)] with z hz
      rw [hz, zero_smul]
    rw [this.fderiv_eq]; simp

theorem _root_.HarmonicMaps.box_int {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasureSpace W] [BorelSpace W]
    [IsLocallyFiniteMeasure (volume : Measure W)] {f : W → W → ℝ} {K L : Set W} (hK : IsCompact K) (hL : IsCompact L)
    (cf : ContinuousOn (fun x : W × W => f x.1 x.2) (K ×ˢ L)) :
    ∫ x in K ×ˢ L, f x.1 x.2 ∂(volume.prod volume) = ∫ y in K, ∫ z in L, f y z ∧ IntegrableOn (fun y => ∫ z in L, f y z) K := by
  have : ProperSpace W := FiniteDimensional.proper ℝ W
  have i : IntegrableOn (fun x : W × W => f x.1 x.2) (K ×ˢ L) (volume.prod volume) := cf.integrableOn_compact (hK.prod hL)
  refine ⟨setIntegral_prod _ i, ?_⟩
  rw [IntegrableOn, ← Measure.prod_restrict] at i
  exact i.integral_prod_left

/-- The integrand for the second difference. -/
def flow (φ : A.E → ℝ) (e : A.E) (h : ℝ) (y ζ : A.E) : ℝ := w.wt y*w.g (h, y, ζ)*(quo φ (h, y, w.τ y ζ)*⟪w.τ y ζ, e⟫)

theorem quo_all {φ : A.E → ℝ} (sφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (quo φ) :=
  contDiffOn_univ.mp (quo_smooth isOpen_univ sφ.contDiffOn isOpen_univ fun _ _ _ _ => mem_univ _)

theorem flow_smooth {φ : A.E → ℝ} (sφ : ContDiff ℝ ∞ φ) (e : A.E) :
    ContDiffOn ℝ ∞ (fun x : ℝ × A.E × A.E => w.flow φ e x.1 x.2.1 x.2.2) (Ioo (-w.h₀) w.h₀ ×ˢ ball 0 w.r ×ˢ univ) := by
  have m : MapsTo (fun x : ℝ × A.E × A.E => x.2.1) (Ioo (-w.h₀) w.h₀ ×ˢ ball 0 w.r ×ˢ univ) (ball 0 w.r) := fun x hx => hx.2.1
  have t₀ : ContDiffOn ℝ ∞ (fun x : ℝ × A.E × A.E => w.τ x.2.1) (Ioo (-w.h₀) w.h₀ ×ˢ ball 0 w.r ×ˢ univ) := w.sτ.comp (by fun_prop) m
  have t : ContDiffOn ℝ ∞ (fun x : ℝ × A.E × A.E => w.τ x.2.1 x.2.2) (Ioo (-w.h₀) w.h₀ ×ˢ ball 0 w.r ×ˢ univ) := t₀.clm_apply (by fun_prop)
  have q₁ : ContDiffOn ℝ ∞ (fun x : ℝ × A.E × A.E => (x.1, x.2.1, w.τ x.2.1 x.2.2)) (Ioo (-w.h₀) w.h₀ ×ˢ ball 0 w.r ×ˢ univ) :=
    contDiff_fst.contDiffOn.prodMk ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk t)
  exact ((w.wt_smooth.comp (by fun_prop) m).mul w.smooth).mul (((quo_all sφ).comp_contDiffOn q₁).mul (t.inner ℝ contDiffOn_const))

set_option maxHeartbeats 1000000 in
theorem drift_weak {φ : A.E → ℝ} (sφ : ContDiff ℝ ∞ φ) (sub : tsupport φ ⊆ ball 0 w.r) (e : A.E) :
    ∫ y in ball (0 : A.E) w.r, φ y*(w.wt y*⟪w.τ y (w.drift (0, y)), e⟫) = 0 := by
  have r0 := w.r0
  have h₀0 := w.h0
  have R0 : 0 < w.R := by linarith [w.hR]
  obtain ⟨ρ, ⟨ρ0, ρr⟩, hρ⟩ := exists_pos_lt_subset_ball r0 (isClosed_tsupport φ) sub
  have φ0 (y : A.E) (hy : y ∉ ball (0 : A.E) ρ) : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hρ h)
  let ρ' := (ρ+w.r)/2
  let h₁ := min w.h₀ ((w.r-ρ)/(4*w.R))
  have h₁0 : 0 < h₁ := lt_min h₀0 (div_pos (by linarith) (by positivity))
  have hh₁ : h₁*(4*w.R) ≤ w.r-ρ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have big {h : ℝ} (hh : h ∈ Ioo (-h₁) h₁) : h ∈ Ioo (-w.h₀) w.h₀ := Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) hh
  have ρ'r : closedBall (0 : A.E) ρ' ⊆ ball 0 w.r := closedBall_subset_ball (by simp only [ρ']; linarith)
  have cτ : ContDiffOn ℝ ∞ w.τ (ball 0 w.r) := w.sτ
  let Ψ := w.flow φ e
  let S : Set (A.E × A.E) := closedBall 0 ρ' ×ˢ closedBall 0 w.R
  have cS : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have sq := quo_all sφ
  have sΨ : ContDiffOn ℝ ∞ (fun x : ℝ × A.E × A.E => Ψ x.1 x.2.1 x.2.2) (Ioo (-h₁) h₁ ×ˢ S) :=
    (w.flow_smooth sφ e).mono (prod_mono (fun h hh => big hh) (prod_mono ρ'r (subset_univ _)))
  let F (h : ℝ) : ℝ := ∫ x in S, Ψ h x.1 x.2 ∂(volume.prod volume)
  have cF : ContinuousOn F (Ioo (-h₁) h₁) := (ContDiffOn.parametric_integral (n := ⊤) isOpen_Ioo cS subset_rfl
    (f := fun (h : ℝ) (x : A.E × A.E) => Ψ h x.1 x.2) sΨ cS.measure_lt_top.ne).continuousOn
  let D (h : ℝ) : ℝ := ∫ y in closedBall (0 : A.E) ρ', φ y*(w.wt y*⟪w.τ y (w.drift (h, y)), e⟫)
  have cD : ContinuousOn D (Ioo (-h₁) h₁) := by
    have m : MapsTo (fun x : ℝ × A.E => x.2) (Ioo (-h₁) h₁ ×ˢ closedBall 0 ρ') (ball 0 w.r) := fun x hx => ρ'r hx.2
    have t₁ : ContDiffOn ℝ ∞ (fun x : ℝ × A.E => w.τ x.2) (Ioo (-h₁) h₁ ×ˢ closedBall 0 ρ') := cτ.comp contDiff_snd.contDiffOn m
    have t₂ : ContDiffOn ℝ ∞ w.drift (Ioo (-h₁) h₁ ×ˢ closedBall 0 ρ') := w.drift_smooth.mono (prod_mono (fun h hh => big hh) ρ'r)
    have t₃ : ContDiffOn ℝ ∞ (fun x : ℝ × A.E => φ x.2*(w.wt x.2*⟪w.τ x.2 (w.drift x), e⟫)) (Ioo (-h₁) h₁ ×ˢ closedBall 0 ρ') :=
      (sφ.comp_contDiffOn contDiff_snd.contDiffOn).mul ((w.wt_smooth.comp contDiff_snd.contDiffOn m).mul ((t₁.clm_apply t₂).inner ℝ contDiffOn_const))
    exact (ContDiffOn.parametric_integral (n := ⊤) isOpen_Ioo (isCompact_closedBall (0 : A.E) ρ') subset_rfl
      (f := fun (h : ℝ) (y : A.E) => φ y*(w.wt y*⟪w.τ y (w.drift (h, y)), e⟫)) t₃ measure_closedBall_lt_top.ne).continuousOn
  have full (h : ℝ) : D h = ∫ y in ball (0 : A.E) w.r, φ y*(w.wt y*⟪w.τ y (w.drift (h, y)), e⟫) := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball ρ'r fun y hy => ?_).symm
    rw [φ0 y fun h => hy.2 (ball_subset_closedBall (ball_subset_ball (by simp only [ρ']; linarith) h)), zero_mul]
  have gone {h : ℝ} (hh : h ∈ Ioo (-h₁) h₁) (h0 : h ≠ 0) {y : A.E} (hy : y ∈ ball (0 : A.E) w.r) (hy' : y ∉ closedBall (0 : A.E) ρ') {ζ : A.E} (hζ : ‖ζ‖ ≤ w.R) :
      quo φ (h, y, w.τ y ζ) = 0 := by
    have q := quo_eq isOpen_univ convex_univ sφ.contDiffOn (h := h) (z := y) (s := w.τ y ζ) (mem_univ _) (mem_univ _)
    have n : ‖h • w.τ y ζ‖ ≤ h₁*(2*w.R) := by
      rw [norm_smul]
      have := (near_one (w.near y hy)).1
      have a := (abs_lt.mpr hh).le
      have b : ‖w.τ y ζ‖ ≤ 2*w.R := (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
      exact mul_le_mul a b (norm_nonneg _) h₁0.le
    rw [mem_closedBall_zero_iff, not_le] at hy'
    rw [φ0 y, φ0 (y+h • w.τ y ζ), sub_zero] at q
    · exact (smul_eq_zero.mp q).resolve_left h0
    · rw [mem_ball_zero_iff, not_lt]
      have := norm_sub_le (y+h • w.τ y ζ) (h • w.τ y ζ)
      rw [add_sub_cancel_right] at this
      simp only [ρ'] at hy'
      linarith
    · rw [mem_ball_zero_iff, not_lt]
      simp only [ρ'] at hy'
      linarith
  have box {h : ℝ} (hh : h ∈ Ioo (-h₁) h₁) := box_int (isCompact_closedBall (0 : A.E) ρ') (isCompact_closedBall (0 : A.E) w.R)
    (f := Ψ h) (sΨ.continuousOn.comp (by fun_prop : Continuous fun x : A.E × A.E => (h, x)).continuousOn fun x hx => ⟨hh, hx⟩)
  have fub {h : ℝ} (hh : h ∈ Ioo (-h₁) h₁) : F h = ∫ y in closedBall (0 : A.E) ρ', ∫ ζ in closedBall (0 : A.E) w.R, Ψ h y ζ := (box hh).1
  have rad {h : ℝ} (hh : h ∈ Ioo (-h₁) h₁) {y : A.E} (hy : y ∈ ball (0 : A.E) w.r) : ∫ ζ in closedBall (0 : A.E) w.R, Ψ h y ζ = ∫ ζ, Ψ h y ζ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ => ?_
    rw [mem_closedBall_zero_iff, not_le] at hζ
    simp only [Ψ, flow, w.zero h (big hh) y hy ζ hζ.le, mul_zero, zero_mul]
  have key {h : ℝ} (h0 : 0 < h) (hh : h < h₁) : 2*D h+F h = 0 := by
    have hh' : h ∈ Ioo (-h₁) h₁ := ⟨by linarith, hh⟩
    have F' : F h = ∫ y in ball (0 : A.E) w.r, ∫ ζ, Ψ h y ζ := by
      rw [fub hh', setIntegral_congr_fun measurableSet_closedBall fun y hy => rad hh' (ρ'r hy)]
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball ρ'r fun y hy => ?_).symm
      rw [← rad hh' hy.1]
      refine (setIntegral_congr_fun measurableSet_closedBall fun ζ hζ => ?_).trans (integral_zero' _ _)
      simp only [Ψ, flow, gone hh' h0.ne' hy.1 hy.2 (mem_closedBall_zero_iff.mp hζ), zero_mul, mul_zero]; rfl
    have sy := w.symm h h0 (hh.trans_le (min_le_left _ _)) ρ (by nlinarith) (fun y y' => φ y*⟪y'-y, e⟫)
      ((sφ.continuous.comp continuous_fst).mul (by fun_prop)) fun y y' hy _ => by rw [φ0 y fun h => hy (ball_subset_closedBall h), zero_mul]
    have cl (y : A.E) : Continuous fun ζ => ⟪w.τ y ζ, e⟫ := by fun_prop
    have il {y : A.E} (hy : y ∈ ball (0 : A.E) w.r) : ∫ ζ, w.g (h, y, ζ)*⟪w.τ y ζ, e⟫ = h*⟪w.τ y (w.drift (h, y)), e⟫ := by
      let l : A.E →L[ℝ] ℝ := (innerSL ℝ e).comp (w.τ y)
      have := l.integral_comp_comm (w.g_int (big hh') hy (u := fun ζ => ζ) continuous_id)
      rw [w.drift_eq (big hh') hy, map_smul] at this
      have e₁ (v : A.E) : l v = ⟪w.τ y v, e⟫ := by change ⟪e, w.τ y v⟫ = _; exact real_inner_comm _ _
      simp only [map_smul l, e₁, smul_eq_mul] at this
      exact this
    have L : ∫ y in ball (0 : A.E) w.r, ∫ ζ, dens (cometric A p y)*w.g (h, y, ζ)*(φ y*⟪y+h • w.τ y ζ-y, e⟫) = h^2*D h := by
      rw [full, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
      beta_reduce
      have : ∫ ζ, dens (cometric A p y)*w.g (h, y, ζ)*(φ y*⟪y+h • w.τ y ζ-y, e⟫) = ∫ ζ, (dens (cometric A p y)*φ y*h)*(w.g (h, y, ζ)*⟪w.τ y ζ, e⟫) := by
        refine integral_congr_ae (.of_forall fun ζ => ?_)
        beta_reduce
        rw [add_sub_cancel_left, real_inner_smul_left]; ring
      rw [this, integral_const_mul, il hy, wt]; ring
    have Rr : ∫ y in ball (0 : A.E) w.r, ∫ ζ, dens (cometric A p y)*w.g (h, y, ζ)*(φ (y+h • w.τ y ζ)*⟪y-(y+h • w.τ y ζ), e⟫) = -(h^2*D h)-h^2*F h := by
      have i₁ : IntegrableOn (fun y => h^2*(φ y*(w.wt y*⟪w.τ y (w.drift (h, y)), e⟫))) (ball (0 : A.E) w.r) := by
        have c : ContinuousOn (fun y => φ y*(w.wt y*⟪w.τ y (w.drift (h, y)), e⟫)) (ball 0 w.r) := by
          refine sφ.continuous.continuousOn.mul (w.wt_smooth.continuousOn.mul (ContinuousOn.inner (cτ.continuousOn.clm_apply ?_) continuousOn_const))
          exact w.drift_smooth.continuousOn.comp (by fun_prop) fun y hy => ⟨big hh', hy⟩
        refine Integrable.const_mul ?_ _
        refine ((c.mono ρ'r).integrableOn_compact (isCompact_closedBall _ _)).of_forall_sdiff_eq_zero measurableSet_ball fun y hy => ?_
        rw [φ0 y fun h => hy.2 (ball_subset_closedBall (ball_subset_ball (by simp only [ρ']; linarith) h)), zero_mul]
      have i₂ : IntegrableOn (fun y => h^2*∫ ζ, Ψ h y ζ) (ball (0 : A.E) w.r) := by
        have c := (box hh').2
        refine Integrable.const_mul ?_ _
        refine (c.congr_fun (fun y hy => rad hh' (ρ'r hy)) measurableSet_closedBall).of_forall_sdiff_eq_zero measurableSet_ball fun y hy => ?_
        rw [← rad hh' hy.1]
        refine (setIntegral_congr_fun measurableSet_closedBall fun ζ hζ => ?_).trans (integral_zero' _ _)
        simp only [Ψ, flow, gone hh' h0.ne' hy.1 hy.2 (mem_closedBall_zero_iff.mp hζ), zero_mul, mul_zero]; rfl
      have sp := integral_sub i₁.neg i₂
      simp only [Pi.neg_apply] at sp
      rw [full, F', ← integral_const_mul, ← integral_const_mul, ← integral_neg, ← sp]
      refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
      beta_reduce
      have j₁ := (w.g_int (big hh') hy (cl y)).const_mul (dens (cometric A p y)*φ y*h)
      have cq : Continuous fun ζ => quo φ (h, y, w.τ y ζ)*⟪w.τ y ζ, e⟫ :=
        (sq.continuous.comp (by fun_prop : Continuous fun ζ : A.E => (h, y, w.τ y ζ))).mul (cl y)
      have j₂ := (w.g_int (big hh') hy cq).const_mul (dens (cometric A p y)*h^2)
      simp only [smul_eq_mul] at j₁ j₂
      have : ∫ ζ, dens (cometric A p y)*w.g (h, y, ζ)*(φ (y+h • w.τ y ζ)*⟪y-(y+h • w.τ y ζ), e⟫) =
          -(∫ ζ, (dens (cometric A p y)*φ y*h)*(w.g (h, y, ζ)*⟪w.τ y ζ, e⟫))-
            ∫ ζ, (dens (cometric A p y)*h^2)*(w.g (h, y, ζ)*(quo φ (h, y, w.τ y ζ)*⟪w.τ y ζ, e⟫)) := by
        have sp := integral_sub j₁.neg j₂
        simp only [Pi.neg_apply] at sp
        rw [← integral_neg, ← sp]
        refine integral_congr_ae (.of_forall fun ζ => ?_)
        beta_reduce
        have q := quo_eq isOpen_univ convex_univ sφ.contDiffOn (h := h) (z := y) (s := w.τ y ζ) (mem_univ _) (mem_univ _)
        rw [smul_eq_mul] at q
        have q' : φ (y+h • w.τ y ζ) = φ y+h*quo φ (h, y, w.τ y ζ) := by linarith
        rw [q', sub_add_cancel_left, inner_neg_left, real_inner_smul_left]; ring
      rw [this, integral_const_mul, il hy, ← integral_const_mul (h^2)]
      congr 1
      · simp only [wt]; ring
      · refine integral_congr_ae (.of_forall fun ζ => ?_)
        simp only [Ψ, flow, wt]; ring
    rw [L, Rr] at sy
    have : h^2*(2*D h+F h) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  have z0 : (0 : ℝ) ∈ Ioo (-h₁) h₁ := ⟨by linarith, h₁0⟩
  have lim : 2*D 0+F 0 = 0 := by
    have c : ContinuousAt (fun h => 2*D h+F h) 0 :=
      ((continuousOn_const.mul cD).add cF).continuousAt (Ioo_mem_nhds z0.1 z0.2)
    refine tendsto_nhds_unique (c.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] (0 : ℝ)) _) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h₁0] with h hh using (key hh.1 hh.2).symm
  have F0 : F 0 = 0 := by
    obtain ⟨m, -, hm⟩ := exists_moment A.E
    rw [fub z0]
    have e₁ (y : A.E) (hy : y ∈ closedBall (0 : A.E) ρ') : ∫ ζ in closedBall (0 : A.E) w.R, Ψ 0 y ζ = m*(w.wt y*fderiv ℝ φ y (cometric A p y e)) := by
      have hy' := ρ'r hy
      rw [rad z0 hy']
      have : (fun ζ => Ψ 0 y ζ) = fun ζ => w.wt y*(bell (‖ζ‖^2)*(fderiv ℝ φ y (w.τ y ζ)*⟪w.τ y ζ, e⟫)) := by
        funext ζ
        have : quo φ (0, y, w.τ y ζ) = fderiv ℝ φ y (w.τ y ζ) := by simp [quo]
        simp only [Ψ, flow, this, w.centre y hy' ζ]; ring
      rw [this, integral_const_mul, w.flux hm e hy']; ring
    rw [setIntegral_congr_fun measurableSet_closedBall e₁, integral_const_mul]
    have b := w.by_parts sφ sub e
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball ρ'r fun y hy => ?_] at b
    · rw [b, mul_zero]
    · have : y ∉ tsupport φ := fun h => hy.2 (ball_subset_closedBall (ball_subset_ball (by simp only [ρ']; linarith) (hρ h)))
      rw [(notMem_tsupport_iff_eventuallyEq.mp this).fderiv_eq]; simp
  rw [← full]
  linarith

/-- There is no drift. -/
theorem drift_zero {y : A.E} (hy : y ∈ ball (0 : A.E) w.r) : w.drift (0, y) = 0 := by
  have h₀0 := w.h0
  have cd : ContinuousOn (fun y => w.drift (0, y)) (ball 0 w.r) :=
    w.drift_smooth.continuousOn.comp (by fun_prop) fun y hy => ⟨⟨by linarith, h₀0⟩, hy⟩
  have z (e : A.E) : w.wt y*⟪w.τ y (w.drift (0, y)), e⟫ = 0 := by
    have c : ContinuousOn (fun y => w.wt y*⟪w.τ y (w.drift (0, y)), e⟫) (ball 0 w.r) :=
      w.wt_smooth.continuousOn.mul (ContinuousOn.inner (w.sτ.continuousOn.clm_apply cd) continuousOn_const)
    have ae := isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (volume : Measure A.E)) (c.locallyIntegrableOn measurableSet_ball) fun φ sφ cφ sub => by
      have := w.drift_weak sφ sub e
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hy (sub h), zero_mul]] at this
      exact this
    exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_ball).mpr ae) isOpen_ball c continuousOn_const hy
  have p0 : 0 < w.wt y := dens_pos (cometric_det A p (ball_subset_ball (by linarith [w.room, w.r0]) hy))
  have t : w.τ y (w.drift (0, y)) = 0 := ext_inner_right ℝ fun e => by
    rw [inner_zero_left]; exact (mul_eq_zero.mp (z e)).resolve_left p0.ne'
  exact (map_eq_zero_iff (w.τ y) (det_bij (w.det y hy).ne').1).mp t

/-- The mean of the steps is of smaller order than the width. -/
theorem mean_small {ε : ℝ} (ε0 : 0 < ε) : ∃ h₁, 0 < h₁ ∧ h₁ ≤ w.h₀/2 ∧ ∀ h, 0 < h → h < h₁ → ∀ y ∈ closedBall (0 : A.E) (w.r/2),
    ‖∫ ζ, w.g (h, y, ζ) • ζ‖ ≤ ε*h := by
  have h₀0 := w.h0
  have r0 := w.r0
  have sub : Icc (-(w.h₀/2)) (w.h₀/2) ×ˢ closedBall (0 : A.E) (w.r/2) ⊆ Ioo (-w.h₀) w.h₀ ×ˢ ball 0 w.r :=
    prod_mono (fun h hh => ⟨by linarith [hh.1], by linarith [hh.2]⟩) (closedBall_subset_ball (by linarith))
  have uc := (isCompact_Icc.prod (isCompact_closedBall (0 : A.E) (w.r/2))).uniformContinuousOn_of_continuous (w.drift_smooth.continuousOn.mono sub)
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp uc ε ε0
  refine ⟨min δ (w.h₀/2), by positivity, min_le_right _ _, fun h h0 hh y hy => ?_⟩
  have h1 := lt_min_iff.mp hh
  have m₁ : (h, y) ∈ Icc (-(w.h₀/2)) (w.h₀/2) ×ˢ closedBall (0 : A.E) (w.r/2) := ⟨⟨by linarith, h1.2.le⟩, hy⟩
  have m₂ : ((0 : ℝ), y) ∈ Icc (-(w.h₀/2)) (w.h₀/2) ×ˢ closedBall (0 : A.E) (w.r/2) := ⟨⟨by linarith, by linarith⟩, hy⟩
  have d := hδ _ m₁ _ m₂ (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero, abs_of_pos h0]; exact h1.1)
  rw [w.drift_zero (sub m₂).2, dist_zero_right] at d
  rw [w.drift_eq (sub m₁).1 (sub m₁).2, norm_smul, Real.norm_eq_abs, abs_of_pos h0, mul_comm]
  gcongr
end Walk
end HarmonicMaps
