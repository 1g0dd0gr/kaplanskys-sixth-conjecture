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

public import LeanK6.SphereIntegrality.HarmonicMaps.Weights
public import LeanK6.SphereIntegrality.HarmonicMaps.Cutoff
public import LeanK6.SphereIntegrality.HarmonicMaps.Removable
public import LeanK6.Rigidity.HarmonicForms.ClosedHermitianForm
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Harmonic norms and their power sums

`HarmonicNorm A n ρ` is the output of the existence theorem for harmonic maps
to the building of `GL(W)` over a local field: an equivariant family of split
norms, locally Lipschitz, with a flat orthogonal frame and pluriharmonic
weights away from a closed set of vanishing measure in codimension one. The
power sums of the `(1,0)`-parts of the weights extend to holomorphic
symmetric forms. -/
noncomputable section
namespace HarmonicMaps
open MeasureTheory Set Filter Topology Metric Module
open LeanK6.PeriodMaps.Harmonic
open scoped ContDiff NNReal

attribute [local instance] InnerProductSpace.complexToReal

/-- Vanishing Hausdorff measure in real codimension one. -/
def Small {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Set E) : Prop :=
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  μH[(finrank ℝ E : ℝ)-1] S = 0

theorem Small.mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S T : Set E} (h : Small S)
    (sub : T ⊆ S) : Small T := measure_mono_null sub h

theorem Small.thin {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [i : MeasurableSpace E] [j : BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {S K : Set E}
    (cK : IsCompact K) (cS : IsCompact (S ∩ K)) (h : Small (S ∩ K)) : Thin μ S K := by
  have h : μH[(finrank ℝ E : ℝ)-1] (S ∩ K) = 0 := by
    have := j.measurable_eq
    subst this
    exact h
  by_cases d : finrank ℂ E = 0
  · -- in dimension zero the set is empty
    have d' : finrank ℝ E = 0 := by rw [finrank_real_of_complex, d]
    have sub : Subsingleton E := finrank_zero_iff.mp d
    have empty : S ∩ K = ∅ := by
      by_contra ne
      obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.mp ne
      rw [Measure.hausdorffMeasure_apply, d'] at h
      have := le_iSup₂ (f := fun (r : ENNReal) (_ : 0 < r) => ⨅ (t : ℕ → Set E) (_ : S ∩ K ⊆ ⋃ n, t n)
        (_ : ∀ n, ediam (t n) ≤ r), ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n)^((0 : ℕ)-1 : ℝ)) 1 one_pos
      rw [h] at this
      refine absurd this (not_le.mpr ?_)
      refine lt_of_lt_of_le (b := ⊤) (by simp) (le_iInf₂ fun t cov => le_iInf fun _ => ?_)
      obtain ⟨n, hn⟩ := mem_iUnion.mp (cov hx)
      refine le_trans ?_ (le_tsum _ n)
      rw [ciSup_pos ⟨x, hn⟩, ediam_subsingleton (subsingleton_of_subsingleton), ENNReal.zero_rpow_of_neg (by norm_num)]
    exact fun ε ε0 => ⟨fun _ => 1, contDiff_const, fun _ => ⟨zero_le_one, le_rfl⟩, by simp [empty],
      by simp [ε0.le], by simp [ε0.le]⟩
  · refine thin_of_hausdorff μ cK cS ?_ h
    rw [finrank_real_of_complex]
    omega

theorem Thin.null {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {S K : Set E} (cK : IsCompact K)
    (cS : IsCompact (S ∩ K)) (h : Thin μ S K) : μ (S ∩ K) = 0 := by
  have fin : μ (S ∩ K) ≠ ⊤ := cS.measure_lt_top.ne
  refine ((ENNReal.toReal_eq_zero_iff _).mp ?_).resolve_right fin
  refine le_antisymm (le_of_forall_pos_le_add fun ε ε0 => ?_) ENNReal.toReal_nonneg
  obtain ⟨χ, sχ, h01, off, i₁, -⟩ := h ε ε0
  have cχ := sχ.continuous
  rw [zero_add]
  refine le_trans ?_ i₁
  have e : (μ (S ∩ K)).toReal = ∫ x in K, (S ∩ K).indicator (fun _ => (1 : ℝ)) x ∂μ := by
    rw [setIntegral_indicator cS.measurableSet, inter_eq_right.mpr inter_subset_right, setIntegral_const]
    simp [Measure.real]
  rw [e]
  refine setIntegral_mono ?_ (ContinuousOn.integrableOn_compact cK (by fun_prop)) fun x => ?_
  · exact ((integrable_indicator_iff cS.measurableSet).mpr (integrableOn_const fin)).integrableOn
  · by_cases hx : x ∈ S ∩ K
    · rw [indicator_of_mem hx]
      have := (off x hx).self_of_nhds
      simp [this]
    · rw [indicator_of_notMem hx]
      exact sub_nonneg.mpr (h01 x).2

/-- The symmetric power of a linear form. -/
def tens {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (k : ℕ) (L : E →L[ℂ] ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => E) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compContinuousLinearMap fun _ => L

theorem tens_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (k : ℕ) (L : E →L[ℂ] ℂ)
    (w : Fin k → E) : tens k L w = ∏ l, L (w l) := rfl

theorem tens_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (k : ℕ) :
    ContDiff ℂ ∞ (tens (E := E) k) := by
  let T := ContinuousMultilinearMap.compContinuousLinearMapLRight (E := fun _ : Fin k => E)
    (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ)
  have : ContDiff ℂ ∞ fun L : E →L[ℂ] ℂ => T fun _ => L := T.contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id)
  exact this

theorem tens_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (k : ℕ) {L : E →L[ℂ] ℂ} {C : ℝ}
    (C0 : 0 ≤ C) (h : ‖L‖ ≤ C) : ‖tens k L‖ ≤ C^k := by
  refine ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg C0 k) fun w => ?_
  have e : C^k*∏ i, ‖w i‖ = ∏ i, C*‖w i‖ := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [tens_apply, norm_prod, e]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => L.le_of_opNorm_le h (w l)

/-- The real part of a holomorphic function and its derivative. -/
theorem fderiv_re {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → ℂ} {z : E}
    (h : DifferentiableAt ℂ g z) :
    HasFDerivAt (fun y => (g y).re) (Complex.reCLM.comp ((fderiv ℂ g z).restrictScalars ℝ)) z :=
  Complex.reCLM.hasFDerivAt.comp z (h.hasFDerivAt.restrictScalars ℝ)

theorem eq_of_re {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {L L' : E →L[ℂ] ℂ}
    (h : Complex.reCLM.comp (L.restrictScalars ℝ) = Complex.reCLM.comp (L'.restrictScalars ℝ)) : L = L' := by
  ext w
  have a : (L w).re = (L' w).re := congrArg (fun T : E →L[ℝ] ℝ => T w) h
  have b : (L (Complex.I • w)).re = (L' (Complex.I • w)).re :=
    congrArg (fun T : E →L[ℝ] ℝ => T (Complex.I • w)) h
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, Complex.I_mul_re, Complex.I_mul_re] at b
  exact Complex.ext a (neg_injective b)

theorem norm_of_re {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {L : E →L[ℂ] ℂ} {C : ℝ} (C0 : 0 ≤ C)
    (h : ‖Complex.reCLM.comp (L.restrictScalars ℝ)‖ ≤ C) : ‖L‖ ≤ 2*C := by
  refine L.opNorm_le_bound (by positivity) fun w => ?_
  have a : ‖(L w).re‖ ≤ C*‖w‖ := ContinuousLinearMap.le_of_opNorm_le _ h w
  have b : ‖(L (Complex.I • w)).re‖ ≤ C*‖Complex.I • w‖ := ContinuousLinearMap.le_of_opNorm_le _ h _
  rw [map_smul, smul_eq_mul, Complex.I_mul_re, norm_neg, norm_turn] at b
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Real.norm_eq_abs] at a b
  linarith

section Match
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}
  {W : Type} [AddCommGroup W] [Module K W]

/-- The derivative of the logarithm of a norm on an orthogonal basis at a
point is one of the derivatives of the weights in a flat frame. -/
theorem match_deriv {N : E → W → ℝ} {z : E} {b e : Basis (Fin n) K W} {u : E → Fin n → ℝ} {w : Fin n → ℝ}
    (near : ∀ᶠ y in 𝓝 z, N y = wnorm b (u y)) {D : Fin n → E →L[ℝ] ℝ}
    (du : ∀ i, HasFDerivAt (fun y => u y i) (D i) z) (at_ : N z = wnorm e w) :
    ∃ π : Equiv.Perm (Fin n), ∀ i (L : E →L[ℝ] ℝ),
      HasFDerivAt (fun y => Real.log (N y (e i))) L z → L = D (π i) := by
  obtain ⟨π, hπ⟩ := match_bases b e (u z) w (near.self_of_nhds.symm.trans at_)
  refine ⟨π, fun i L hL => ?_⟩
  obtain ⟨ne, hw⟩ := hπ i
  let a := b.repr (e i) (π i)
  have low : ∀ᶠ y in 𝓝 z, Real.log ‖a‖+u y (π i) ≤ Real.log (N y (e i)) := by
    filter_upwards [near] with y hy
    have p : 0 < ‖a‖ := norm_pos_iff.mpr ne
    rw [← Real.log_exp (u y (π i)), ← Real.log_mul p.ne' (Real.exp_pos _).ne', hy]
    exact Real.log_le_log (mul_pos p (Real.exp_pos _)) (coord_le b (u y) (e i) (π i))
  have eq : Real.log (N z (e i)) = Real.log ‖a‖+u z (π i) := by
    rw [at_, wnorm_basis, Real.log_exp, hw]
  have d := hL.sub ((du (π i)).const_add (Real.log ‖a‖))
  have m : IsLocalMin (fun y => Real.log (N y (e i))-(Real.log ‖a‖+u y (π i))) z := by
    filter_upwards [low] with y hy
    rw [eq, sub_self]
    exact sub_nonneg.mpr hy
  exact sub_eq_zero.mp (m.hasFDerivAt_eq_zero d)
end Match

/-- A function which is holomorphic near a point. -/
def HoloAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℂ) (z : E) : Prop :=
  ∀ᶠ y in 𝓝 z, ContDiffAt ℂ ∞ f y

namespace HoloAt
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {z : E}

theorem eventually (h : HoloAt f z) : ∀ᶠ y in 𝓝 z, HoloAt f y := h.eventually_nhds
theorem contDiffAt (h : HoloAt f z) : ContDiffAt ℂ 2 f z := by
  exact_mod_cast contDiffAt_infty.mp (Filter.Eventually.self_of_nhds h) 2
theorem differentiableAt (h : HoloAt f z) : DifferentiableAt ℂ f z := h.contDiffAt.differentiableAt two_ne_zero
theorem deriv (h : HoloAt f z) : ContDiffAt ℂ 1 (fderiv ℂ f) z := h.contDiffAt.fderiv_right (by norm_num)
end HoloAt

/-- An equivariant harmonic norm over a local field. -/
structure HarmonicNorm {Γ X : Type} [Group Γ] [MulAction Γ X] (A : Elliptic.ClosedHermitianForm Γ X)
    {K : Type} [NontriviallyNormedField K] (n : ℕ) {W : Type} [AddCommGroup W] [Module K W]
    (ρ : Γ →* End K W) where
  N : X → W → ℝ
  split : ∀ x, ∃ (b : Basis (Fin n) K W) (u : Fin n → ℝ), N x = wnorm b u
  equivariant : ∀ (g : Γ) x v, N (g • x) (ρ g v) = N x v
  lip : ∀ q, ∀ z ∈ ball (0 : A.E) (A.r q), ∃ (C : ℝ≥0) (s : ℝ), 0 < s ∧ ball z s ⊆ ball 0 (A.r q) ∧
    ∀ v, v ≠ 0 → LipschitzOnWith C (fun y => Real.log (N (A.c q y) v)) (ball z s)
  /-- The singular set. -/
  sing : Set X
  closed : letI := A.top; IsClosed sing
  small : ∀ q, Small {z | z ∈ ball (0 : A.E) (A.r q) ∧ A.c q z ∈ sing}
  frame : ∀ q, ∀ z ∈ ball (0 : A.E) (A.r q), A.c q z ∉ sing →
    ∃ (b : Basis (Fin n) K W) (h : Fin n → A.E → ℂ), (∀ i, HoloAt (h i) z) ∧
      ∀ᶠ y in 𝓝 z, N (A.c q y) = wnorm b fun i => (h i y).re

namespace HarmonicNorm
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {A : Elliptic.ClosedHermitianForm Γ X}
  {K : Type} [NontriviallyNormedField K] {n : ℕ} {W : Type} [AddCommGroup W] [Module K W]
  {ρ : Γ →* End K W} (H : HarmonicNorm A n ρ)

/-- The regular points of a chart. -/
def reg (q : X) : Set A.E := {z | z ∈ ball (0 : A.E) (A.r q) ∧ A.c q z ∉ H.sing}

theorem reg_open (q : X) : IsOpen (H.reg q) := by
  let _ := A.top
  exact (A.cont q).isOpen_inter_preimage isOpen_ball H.closed.isOpen_compl

theorem sing_compact {q : X} {L : Set A.E} (cL : IsCompact L) (sub : L ⊆ ball 0 (A.r q)) :
    IsCompact ({z | A.c q z ∈ H.sing} ∩ L) := by
  let _ := A.top
  rw [inter_comm]
  exact cL.of_isClosed_subset (((A.cont q).mono sub).preimage_isClosed_of_isClosed cL.isClosed H.closed)
    inter_subset_left

theorem sing_thin [MeasurableSpace A.E] [BorelSpace A.E] (μ : Measure A.E) [μ.IsAddHaarMeasure]
    {q : X} {L : Set A.E} (cL : IsCompact L) (sub : L ⊆ ball 0 (A.r q)) :
    Thin μ {z | A.c q z ∈ H.sing} L :=
  Small.thin μ cL (H.sing_compact cL sub) ((H.small q).mono fun _ hz => ⟨sub hz.2, hz.1⟩)

/-- The regular points are dense. -/
theorem reg_dense {q : X} {z : A.E} (hz : z ∈ ball (0 : A.E) (A.r q)) : (𝓝[H.reg q] z).NeBot := by
  let _ : MeasurableSpace A.E := borel A.E
  have : BorelSpace A.E := ⟨rfl⟩
  have : FiniteDimensional ℝ A.E := FiniteDimensional.complexToReal A.E
  have : ProperSpace A.E := FiniteDimensional.proper ℂ A.E
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε ε0
  obtain ⟨s, s0, hs⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
  let r := min (ε/2) (s/2)
  have r0 : 0 < r := lt_min (half_pos ε0) (half_pos s0)
  have sub : closedBall z r ⊆ ball (0 : A.E) (A.r q) :=
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (by linarith))).trans hs
  have cL := isCompact_closedBall z r
  have null := (H.sing_thin (volume : Measure A.E) cL sub).null cL (H.sing_compact cL sub)
  by_contra no
  push Not at no
  have : closedBall z r ⊆ {z | A.c q z ∈ H.sing} ∩ closedBall z r := fun y hy => by
    refine ⟨?_, hy⟩
    by_contra ns
    have := no y ⟨sub hy, ns⟩
    rw [mem_closedBall, dist_comm] at hy
    linarith [min_le_left (ε/2) (s/2)]
  have pos : 0 < volume (closedBall z r) := measure_closedBall_pos _ z r0
  exact pos.ne' (measure_mono_null this null)

/-- The power sum of the `(1,0)`-parts of the weights at a regular point. -/
def form (k : ℕ) (q : X) (z : A.E) : ContinuousMultilinearMap ℂ (fun _ : Fin k => A.E) ℂ :=
  open Classical in if h : z ∈ H.reg q then
    ∑ i, tens k ((1/2 : ℂ) • fderiv ℂ ((H.frame q z h.1 h.2).choose_spec.choose i) z) else 0

variable [IsUltrametricDist K]

theorem form_eq (k : ℕ) {q : X} {z : A.E} (hz : z ∈ H.reg q) {b : Basis (Fin n) K W} {h : Fin n → A.E → ℂ}
    (dh : ∀ i, DifferentiableAt ℂ (h i) z) (near : ∀ᶠ y in 𝓝 z, H.N (A.c q y) = wnorm b fun i => (h i y).re) :
    H.form k q z = ∑ i, tens k ((1/2 : ℂ) • fderiv ℂ (h i) z) := by
  unfold form
  rw [dite_eq_left hz]
  obtain ⟨an, near'⟩ := (H.frame q z hz.1 hz.2).choose_spec.choose_spec
  set b' := (H.frame q z hz.1 hz.2).choose
  set h' := (H.frame q z hz.1 hz.2).choose_spec.choose
  obtain ⟨π, hπ⟩ := match_deriv (e := b') (N := fun y => H.N (A.c q y)) near (fun i => fderiv_re (dh i))
    near'.self_of_nhds
  refine Eq.trans ?_ (Equiv.sum_comp π fun i => tens k ((1/2 : ℂ) • fderiv ℂ (h i) z))
  refine Finset.sum_congr rfl fun i _ => ?_
  have d := (fderiv_re (an i).differentiableAt).congr_of_eventuallyEq (f₁ := fun y => Real.log
    (H.N (A.c q y) (b' i))) (near'.mono fun y hy => by
      beta_reduce; rw [hy, wnorm_basis, Real.log_exp])
  rw [eq_of_re (hπ i _ d)]

theorem form_near (k : ℕ) {q : X} {z : A.E} (hz : z ∈ H.reg q) {b : Basis (Fin n) K W} {h : Fin n → A.E → ℂ}
    (an : ∀ i, HoloAt (h i) z) (near : ∀ᶠ y in 𝓝 z, H.N (A.c q y) = wnorm b fun i => (h i y).re) :
    H.form k q =ᶠ[𝓝 z] fun y => ∑ i, tens k ((1/2 : ℂ) • fderiv ℂ (h i) y) := by
  have ev : ∀ᶠ y in 𝓝 z, ∀ i, HoloAt (h i) y := eventually_all.mpr fun i => (an i).eventually
  filter_upwards [ev, near.eventually_nhds, (H.reg_open q).mem_nhds hz] with y hy ny ry
  exact H.form_eq k ry (fun i => (hy i).differentiableAt) ny

theorem form_smooth (k : ℕ) {q : X} {z : A.E} (hz : z ∈ H.reg q) : ContDiffAt ℂ 1 (H.form k q) z := by
  obtain ⟨b, h, an, near⟩ := H.frame q z hz.1 hz.2
  refine ContDiffAt.congr_of_eventuallyEq ?_ (H.form_near k hz an near)
  refine ContDiffAt.sum fun i _ => ?_
  exact ((tens_smooth k).of_le (by norm_cast)).contDiffAt.comp z
    ((an i).deriv.const_smul (1/2 : ℂ))

/-- The weights in a frame are bounded by the Lipschitz constant. -/
theorem frame_bound {q : X} {z : A.E} {s : ℝ} {C : ℝ≥0} (lip : ∀ v, v ≠ 0 →
    LipschitzOnWith C (fun y => Real.log (H.N (A.c q y) v)) (ball z s)) {y : A.E} (hy : y ∈ ball z s)
    {b : Basis (Fin n) K W} {h : Fin n → A.E → ℂ} (dh : ∀ i, DifferentiableAt ℂ (h i) y)
    (near : ∀ᶠ y in 𝓝 y, H.N (A.c q y) = wnorm b fun i => (h i y).re) (i : Fin n) :
    ‖(1/2 : ℂ) • fderiv ℂ (h i) y‖ ≤ C := by
  have d := (fderiv_re (dh i)).congr_of_eventuallyEq (f₁ := fun y => Real.log
    (H.N (A.c q y) (b i))) (near.mono fun y hy => by
      beta_reduce; rw [hy, wnorm_basis, Real.log_exp])
  have l := norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hy) (lip (b i) (b.ne_zero i))
  rw [d.fderiv] at l
  have := norm_of_re C.coe_nonneg l
  rw [norm_smul]
  norm_num
  linarith

/-- The power sums extend holomorphically near every point. -/
theorem form_extend (k : ℕ) {q : X} {z : A.E} (hz : z ∈ ball (0 : A.E) (A.r q)) :
    ∃ (s : ℝ) (g : A.E → ContinuousMultilinearMap ℂ (fun _ : Fin k => A.E) ℂ), 0 < s ∧
      ball z s ⊆ ball 0 (A.r q) ∧ DifferentiableOn ℂ g (ball z s) ∧
        ∀ y ∈ ball z s ∩ H.reg q, g y = H.form k q y := by
  let _ : MeasurableSpace A.E := borel A.E
  have : BorelSpace A.E := ⟨rfl⟩
  have : ProperSpace A.E := FiniteDimensional.proper ℂ A.E
  obtain ⟨C, s, s0, sub, lip⟩ := H.lip q z hz
  have R0 : 0 < s/2 := half_pos s0
  have in₁ : closedBall z (s/2) ⊆ ball z s := closedBall_subset_ball (by linarith)
  have e : ball z (s/2) \ {y | A.c q y ∈ H.sing} = ball z (s/2) ∩ H.reg q := by
    ext y
    exact ⟨fun h => ⟨h.1, sub (in₁ (ball_subset_closedBall h.1)), h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  obtain ⟨g, dg, hg⟩ := extend_holo (f := H.form k q) (S := {y | A.c q y ∈ H.sing}) (z₀ := z) (B := n*(C : ℝ)^k)
    R0 (by rw [e]; exact isOpen_ball.inter (H.reg_open q))
    (H.sing_thin volume (isCompact_closedBall z _) (in₁.trans sub))
    (fun y hy => H.form_smooth k (e ▸ hy).2) (by positivity) (fun y hy => by
      have hy' := (e ▸ hy : y ∈ ball z (s/2) ∩ H.reg q)
      obtain ⟨b, h, an, near⟩ := H.frame q y hy'.2.1 hy'.2.2
      rw [H.form_eq k hy'.2 (fun i => (an i).differentiableAt) near]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => tens_norm k C.coe_nonneg (H.frame_bound lip
        (in₁ (ball_subset_closedBall hy'.1)) (fun i => (an i).differentiableAt) near i)).trans ?_
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  have in₂ : ball z (s/2/2) ⊆ ball z (s/2) := ball_subset_ball (by linarith)
  exact ⟨s/2/2, g, half_pos R0, (in₂.trans (ball_subset_closedBall.trans in₁)).trans sub, dg,
    fun y hy => hg y ⟨hy.1, hy.2.2⟩⟩

/-- The holomorphic power sums. -/
def G (k : ℕ) (q : X) (z : A.E) : ContinuousMultilinearMap ℂ (fun _ : Fin k => A.E) ℂ :=
  limUnder (𝓝[H.reg q] z) (H.form k q)

theorem G_near (k : ℕ) {q : X} {z : A.E} (hz : z ∈ ball (0 : A.E) (A.r q)) :
    ∃ (s : ℝ) (g : A.E → ContinuousMultilinearMap ℂ (fun _ : Fin k => A.E) ℂ), 0 < s ∧
      ball z s ⊆ ball 0 (A.r q) ∧ DifferentiableOn ℂ g (ball z s) ∧
        (∀ y ∈ ball z s ∩ H.reg q, g y = H.form k q y) ∧ ∀ y ∈ ball z s, H.G k q y = g y := by
  obtain ⟨s, g, s0, sub, dg, hg⟩ := H.form_extend k hz
  refine ⟨s, g, s0, sub, dg, hg, fun y hy => ?_⟩
  have := H.reg_dense (sub hy)
  refine Tendsto.limUnder_eq ?_
  have c : Tendsto g (𝓝[H.reg q] y) (𝓝 (g y)) :=
    (dg.continuousOn.continuousAt (isOpen_ball.mem_nhds hy)).tendsto.mono_left nhdsWithin_le_nhds
  refine c.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hy)] with x h₁ h₂
  exact hg x ⟨h₂, h₁⟩

theorem G_holo (k : ℕ) (q : X) : DifferentiableOn ℂ (H.G k q) (ball 0 (A.r q)) := fun z hz => by
  obtain ⟨s, g, s0, sub, dg, -, e⟩ := H.G_near k hz
  refine DifferentiableAt.differentiableWithinAt ?_
  refine (dg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self s0))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self s0)] with y hy using e y hy

theorem G_reg (k : ℕ) {q : X} {z : A.E} (hz : z ∈ H.reg q) : H.G k q z = H.form k q z := by
  obtain ⟨s, g, s0, sub, dg, hg, e⟩ := H.G_near k hz.1
  rw [e z (mem_ball_self s0), hg z ⟨mem_ball_self s0, hz⟩]
end HarmonicNorm
end HarmonicMaps
