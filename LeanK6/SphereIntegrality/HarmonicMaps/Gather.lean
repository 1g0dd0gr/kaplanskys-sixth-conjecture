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

public import LeanK6.SphereIntegrality.HarmonicMaps.Settle
public import LeanK6.SphereIntegrality.HarmonicMaps.Stable
public import LeanK6.SphereIntegrality.HarmonicMaps.Weave
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The harmonic norm of an equivariant harmonic map

The regular points are those where the map is given in one basis by real parts
of holomorphic functions. Stable points are regular, so the others are small. -/
noncomputable section
namespace HarmonicMaps
open Filter Topology Metric Set Module
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped ContDiff NNReal

attribute [local instance] InnerProductSpace.complexToReal

section Local
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- `hol` as a real linear map. -/
def holL : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℂ] ℂ) :=
  haveI : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  LinearMap.toContinuousLinearMap
    { toFun := hol
      map_add' := fun L L' => by ext v; simp only [hol_apply, _root_.add_apply]; push_cast; ring
      map_smul' := fun r L => by ext v; exact hol_smul r L v }

/-- A pluriharmonic function is locally the real part of a holomorphic function. -/
theorem exists_prim {S : E → ℝ} {y : E} (sS : ContDiffAt ℝ ∞ S y) (l0 : ∀ᶠ z in 𝓝 y, levi S z = 0) :
    ∃ h : E → ℂ, HoloAt h y ∧ ∀ᶠ z in 𝓝 y, (h z).re = S z := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff_ball.mp (((sS.of_le two_inf).eventually two_finite).and l0)
  have H (z) (hz : z ∈ ball y r) := hess_deriv (hr z hz).1
  have t (z) (hz : z ∈ ball y r) (u v : E) : hess S z u (Complex.I • v) = hess S z v (Complex.I • u) := by
    have : hess S z u (Complex.I • v)+hess S z (Complex.I • u) (Complex.I • Complex.I • v) = 0 := by
      rw [← levi_apply, (hr z hz).2]; rfl
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at this
    rw [hess_symm (hr z hz).1 v]
    linarith
  have dω (z) (hz : z ∈ ball y r) : HasFDerivAt (fun z => holL (fderiv ℝ S z)) (holL.comp (hess S z)) z :=
    holL.hasFDerivAt.comp z (H z hz)
  obtain ⟨g, hg⟩ := (convex_ball y r).exists_forall_hasFDerivWithinAt_of_hasFDerivWithinAt_symmetric
    (fun z hz => (dω z hz).hasFDerivWithinAt)
    (fun z hz u _ v _ => by
      change (hess S z u v : ℂ)-Complex.I*(hess S z u (Complex.I • v) : ℂ) = (hess S z v u : ℂ)-Complex.I*(hess S z v (Complex.I • u) : ℂ)
      rw [t z hz, hess_symm (hr z hz).1 u v])
  have dg (z) (hz : z ∈ ball y r) : HasFDerivAt g (holL (fderiv ℝ S z)) z := (hg z hz).hasFDerivAt (isOpen_ball.mem_nhds hz)
  have c1 : ContDiffOn ℂ 1 g (ball y r) := by
    rw [show (1 : ℕ∞ω) = 0+1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun z hz => (dg z hz).differentiableAt.differentiableWithinAt, by simp, contDiffOn_zero.mpr ?_⟩
    exact ContinuousOn.congr (fun z hz => (dω z hz).continuousAt.continuousWithinAt) fun z hz => (dg z hz).fderiv
  have sg : ∀ z ∈ ball y r, ContDiffAt ℂ ∞ g z := fun z hz => by
    let _ : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    exact holo_up isOpen_ball (fun z hz => (c1.contDiffAt (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ)
      (fun z hz => (dg z hz).differentiableAt) hz
  let c : ℝ := S y-(g y).re
  refine ⟨fun z => g z+(c : ℂ), ?_, ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self r0)] with z hz
    exact (sg z hz).add contDiffAt_const
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self r0)] with z hz
    have d : ∀ z ∈ ball y r, HasFDerivWithinAt (fun z => (g z).re-S z) (0 : E →L[ℝ] ℝ) (ball y r) z := fun z hz => by
      have a := (fderiv_re (dg z hz).differentiableAt).sub ((hr z hz).1.differentiableAt (by simp)).hasFDerivAt
      refine (a.congr_fderiv ?_).hasFDerivWithinAt
      ext v
      rw [(dg z hz).fderiv]
      change (hol (fderiv ℝ S z) v).re-fderiv ℝ S z v = 0
      rw [hol_re, sub_self]
    have k := (convex_ball y r).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0) d (fun x _ => by simp) (mem_ball_self r0) hz
    rw [zero_mul] at k
    have := sub_eq_zero.mp (norm_le_zero_iff.mp k)
    rw [Complex.add_re, Complex.ofReal_re]
    simp only [c]; linarith
end Local

section Lip
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Type} [NormedField K] [IsUltrametricDist K] {W : Type} [AddCommGroup W] [Module K W] {n : ℕ}

/-- A map with a local form is locally Lipschitz. -/
theorem Form.lipschitz {u : E → Bld K W n} {y : E} (F : Form u y) :
    ∃ (C : ℝ≥0) (s : ℝ), 0 < s ∧ LipschitzOnWith C u (ball y s) := by
  choose L t ht hL using fun a => ((F.smooth a).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
  obtain ⟨r, r0, hr⟩ := F.near 1 one_pos
  obtain ⟨s, s0, hs⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_all.mpr ht)
  let D : ℝ := ∑ a, (F.κ a : ℝ)⁻¹*(L a : ℝ)^2+1
  have D0 : 0 ≤ D := by positivity
  refine ⟨⟨√D, Real.sqrt_nonneg _⟩, min r s, lt_min r0 s0, LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => ?_⟩
  have m := hr x (ball_subset_ball (min_le_left _ _) hx) x' (ball_subset_ball (min_le_left _ _) hx')
  have k (a) : (F.κ a : ℝ)⁻¹*(bvol F.β (u x).val a-bvol F.β (u x').val a)^2 ≤ (F.κ a : ℝ)⁻¹*(L a : ℝ)^2*‖x-x'‖^2 := by
    have l := (hL a).dist_le_mul x (hs x (ball_subset_ball (min_le_right _ _) hx) a) x' (hs x' (ball_subset_ball (min_le_right _ _) hx') a)
    rw [Real.dist_eq, dist_eq_norm] at l
    have q := pow_le_pow_left₀ (abs_nonneg _) l 2
    rw [sq_abs, mul_pow] at q
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left q (by positivity)
  have e : dist (u x) (u x')^2 ≤ (√D*‖x-x'‖)^2 := by
    rw [mul_pow, Real.sq_sqrt D0]
    refine m.trans ?_
    rw [one_mul, add_mul, one_mul, Finset.sum_mul]
    exact add_le_add (Finset.sum_le_sum fun a _ => k a) le_rfl
  rw [dist_eq_norm x]
  exact (abs_le_of_sq_le_sq' e (by positivity)).2

theorem Bld.val_pos (x : Bld K W n) {v : W} (hv : v ≠ 0) : 0 < x.val v := by
  obtain ⟨b, u, h⟩ := x.2
  rw [h]
  exact wnorm_pos b u hv

theorem Bld.log_lip (x x' : Bld K W n) {v : W} (hv : v ≠ 0) : dist (Real.log (x.val v)) (Real.log (x'.val v)) ≤ dist x x' := by
  have one (x x' : Bld K W n) : Real.log (x.val v)-Real.log (x'.val v) ≤ dist x x' := by
    have := Real.log_le_log (x.val_pos hv) (Bld.val_le x x' v)
    rw [Real.log_mul (Real.exp_pos _).ne' (x'.val_pos hv).ne', Real.log_exp] at this
    linarith
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨one x x', dist_comm x x' ▸ one x' x⟩
end Lip

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K]
  {n : ℕ} {W : Type} [AddCommGroup W] [Module K W]

namespace EMap
variable {A : ClosedHermitianForm Γ X} {ρ : Γ →* End K W} [MeasurableSpace A.E] [BorelSpace A.E] (U : EMap A n ρ)

/-- One basis and holomorphic functions near a point of a chart. -/
def Flat (p : X) (y : A.E) : Prop := ∃ (b : Basis (Fin n) K W) (h : Fin n → A.E → ℂ), (∀ i, HoloAt (h i) y) ∧
  ∀ᶠ z in 𝓝 y, (U.u (A.c p z)).val = wnorm b fun i => (h i z).re

theorem flat_stable [Nontrivial A.E] (n0 : 0 < n) {p : X} {y : A.E} (hy : y ∈ ball (0 : A.E) (A.r p))
    (h : (U.sheets n0).Stable p y) : U.Flat p y := by
  obtain ⟨D, hD, st⟩ := h
  have hP := fun l => U.pluri n0 hy hD l
  obtain ⟨⟨F, f, O⟩, -⟩ := id hD
  obtain ⟨dS, b, c, s, near⟩ := F.settle (w := D.wt) (f := f)
    (fun l => (((O.smooth l).fderiv_right (m := 0) (by simp)).continuousAt).const_smul (D.m l : ℝ)⁻¹) O.inj O.same (by
      filter_upwards [st, isOpen_ball.mem_nhds hy] with x hx mx
      obtain ⟨G, hG⟩ := U.form p mx
      obtain ⟨D', f', O'⟩ := G.exists_sheets n0
      refine ⟨G, fun b hb => ?_⟩
      rw [O'.same b hb]
      exact hx D' ⟨⟨G, f', O'⟩, fun l => lapl_near (O'.sum l) (lapl_sum _ G.smooth hG)⟩ (f' b))
  have prim (a) : ∃ h : A.E → ℂ, HoloAt h y ∧ ∀ᶠ z in 𝓝 y, (h z).re = F.S a z := by
    refine exists_prim (F.smooth a) ?_
    filter_upwards [(dS a).eventually_nhds, hP (f a), ((O.smooth (f a)).of_le two_inf).eventually two_finite] with z hz lz sz
    have e : fderiv ℝ (F.S a) =ᶠ[𝓝 z] fun x => ((F.κ a : ℝ)*(D.m (f a) : ℝ)⁻¹) • fderiv ℝ (D.Q (f a)) x :=
      hz.mono fun x hx => by rw [hx, Sheets.wt, smul_smul]
    have q : hess (F.S a) z = ((F.κ a : ℝ)*(D.m (f a) : ℝ)⁻¹) • hess (D.Q (f a)) z := by
      rw [hess, e.fderiv_eq]
      exact ((hess_deriv sz).const_smul ((F.κ a : ℝ)*(D.m (f a) : ℝ)⁻¹)).fderiv
    ext v w
    rw [levi_apply, q]
    have := congrArg (fun T : A.E →L[ℝ] A.E →L[ℝ] ℝ => T v w) lz
    change hess (D.Q (f a)) z v w+hess (D.Q (f a)) z (Complex.I • v) (Complex.I • w) = 0 at this
    simp only [_root_.smul_apply, smul_eq_mul, ← mul_add, this, mul_zero]; rfl
  choose g hg re using prim
  refine ⟨b, fun i z => (s i : ℂ)+((F.κ (c i) : ℝ)⁻¹ : ℝ)*g (c i) z, fun i => ?_, ?_⟩
  · filter_upwards [hg (c i)] with z hz
    exact contDiffAt_const.add (contDiffAt_const.mul hz)
  · filter_upwards [near, eventually_all.mpr re] with z hz rz
    rw [hz]
    congr 1
    funext i
    rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, rz]

/-- The property does not depend on the chart. -/
theorem flat_change {p q : X} {y z : A.E} (hy : y ∈ ball (0 : A.E) (A.r p)) (hz : z ∈ ball (0 : A.E) (A.r q))
    (e : A.c q z = A.c p y) (h : U.Flat p y) : U.Flat q z := by
  obtain ⟨b, g, hg, near⟩ := h
  obtain ⟨φ, N, oN, zN, -, φz, sφ, -, eq, -⟩ := A.change p q 1 y hy z hz (by rw [e, one_smul])
  have cφ : ContinuousAt φ z := (sφ.contDiffAt (oN.mem_nhds zN)).continuousAt
  have t : Tendsto φ (𝓝 z) (𝓝 y) := by have := cφ.tendsto; rwa [φz] at this
  refine ⟨b, fun i x => g i (φ x), fun i => ?_, ?_⟩
  · filter_upwards [t.eventually (hg i), oN.mem_nhds zN] with x hx mx
    exact hx.comp x (sφ.contDiffAt (oN.mem_nhds mx))
  · filter_upwards [t.eventually near, oN.mem_nhds zN] with x hx mx
    rw [eq x mx, one_smul]; exact hx

/-- **An equivariant harmonic map gives a harmonic norm.** -/
def harmonicNorm [Nontrivial A.E] (n0 : 0 < n) : HarmonicNorm A n ρ where
  N x := (U.u x).val
  split x := (U.u x).2
  equivariant := U.equi
  lip q z hz := by
    obtain ⟨C, s, s0, l⟩ := (U.form q hz).choose.lipschitz
    obtain ⟨t, t0, ht⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
    refine ⟨C, min s t, lt_min s0 t0, (ball_subset_ball (min_le_right _ _)).trans ht, fun v hv => ?_⟩
    exact LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => (Bld.log_lip _ _ hv).trans
      (l.dist_le_mul x (ball_subset_ball (min_le_left _ _) hx) x' (ball_subset_ball (min_le_left _ _) hx'))
  sing := {x | ¬ ∃ p, ∃ y ∈ ball (0 : A.E) (A.r p), A.c p y = x ∧ U.Flat p y}
  closed := by
    let _ := A.top
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    rw [mem_compl_iff, Set.mem_ofPred_eq, not_not] at hx
    obtain ⟨p, y, hy, rfl, b, h, hh, near⟩ := hx
    have ev : ∀ᶠ z in 𝓝 y, U.Flat p z := by
      filter_upwards [eventually_all.mpr fun i => (hh i).eventually, near.eventually_nhds] with z h₁ h₂
      exact ⟨b, h, h₁, h₂⟩
    obtain ⟨s, s0, hs⟩ := Metric.eventually_nhds_iff_ball.mp (ev.and (isOpen_ball.mem_nhds hy))
    refine mem_of_superset ((A.image p (ball y s) (fun z hz => (hs z hz).2) isOpen_ball).mem_nhds
      ⟨y, mem_ball_self s0, rfl⟩) ?_
    rintro - ⟨z, hz, rfl⟩
    rw [mem_compl_iff, Set.mem_ofPred_eq, not_not]
    exact ⟨p, z, (hs z hz).2, rfl, (hs z hz).1⟩
  small q := ((U.sheets n0).unstable_small q).mono fun z hz => ⟨hz.1, fun st =>
    hz.2 ⟨q, z, hz.1, rfl, U.flat_stable n0 hz.1 st⟩⟩
  frame q z hz hs := by
    rw [Set.mem_ofPred_eq, not_not] at hs
    obtain ⟨p, y, hy, e, h⟩ := hs
    exact U.flat_change hy hz e.symm h
end EMap
end HarmonicMaps
