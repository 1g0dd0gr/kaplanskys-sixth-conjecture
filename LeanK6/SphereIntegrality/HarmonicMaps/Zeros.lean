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

public import LeanK6.SphereIntegrality.HarmonicMaps.Harmonic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The zeros of a holomorphic function

Where the function is not locally zero its zeros have measure zero in real
codimension one. They lie in countably many sets where some iterated
derivative vanishes and has a nonzero differential. -/
noncomputable section
namespace HarmonicMaps
open MeasureTheory Set Filter Topology Metric ContinuousLinearMap Module
open scoped ContDiff NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem Small.of_local {S : Set E} (h : ∀ x ∈ S, ∃ u ∈ 𝓝 x, Small (S ∩ u)) : Small S := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  refine measure_null_of_locally_null S fun x hx => ?_
  obtain ⟨u, hu, s⟩ := h x hx
  exact ⟨S ∩ u, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hu), s⟩

theorem Small.iUnion {ι : Type*} [Countable ι] {S : ι → Set E} (h : ∀ i, Small (S i)) : Small (⋃ i, S i) :=
  measure_iUnion_null h

/-- A regular level set of a holomorphic function is small near each point. -/
theorem level_small {g : E → ℂ} {y : E} (sg : ContDiffAt ℂ 1 g y) (dg : fderiv ℂ g y ≠ 0) :
    ∃ u ∈ 𝓝 y, Small ({z | g z = 0} ∩ u) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  set l := fderiv ℂ g y
  obtain ⟨v', hv'⟩ : ∃ v, l v ≠ 0 := by
    by_contra k
    push Not at k
    exact dg (by ext v; exact k v)
  let v := (l v')⁻¹ • v'
  have lv : l v = 1 := by simp only [v, map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hv'
  have v0 : 0 < ‖v‖ := norm_pos_iff.mpr fun h => by rw [h, map_zero] at lv; exact zero_ne_one lv
  let Q := LinearMap.ker (l : E →ₗ[ℂ] ℂ)
  let P (x : E) : Q := ⟨x-l x • v, by
    change l (x-l x • v) = 0
    rw [map_sub, map_smul, lv, smul_eq_mul, mul_one, sub_self]⟩
  have st : HasStrictFDerivAt g l y := sg.hasStrictFDerivAt (sg.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have near := st.isLittleO.def (c := (2*‖v‖)⁻¹) (by positivity)
  rw [nhds_prod_eq] at near
  obtain ⟨u, hu, u', hu', sub⟩ := Filter.mem_prod_iff.mp near
  refine ⟨u ∩ u', inter_mem hu hu', ?_⟩
  set S := {z | g z = 0} ∩ (u ∩ u')
  have anti : AntilipschitzWith 2 (fun x : S => P x) := AntilipschitzWith.of_le_mul_dist fun x x' => by
    have b : ‖g x.1-g x'.1-l (x.1-x'.1)‖ ≤ (2*‖v‖)⁻¹*‖x.1-x'.1‖ := @sub (x.1, x'.1) ⟨x.2.2.1, x'.2.2.2⟩
    rw [show g x.1 = 0 from x.2.1, show g x'.1 = 0 from x'.2.1, sub_self, zero_sub, norm_neg] at b
    have e : x.1-x'.1 = ((P x-P x' : Q) : E)+l (x.1-x'.1) • v := by
      simp only [P, AddSubgroupClass.coe_sub, map_sub, sub_smul]; abel
    have n : ‖x.1-x'.1‖ ≤ ‖P x-P x'‖+‖l (x.1-x'.1)‖*‖v‖ := by
      calc _ = ‖((P x-P x' : Q) : E)+l (x.1-x'.1) • v‖ := congrArg _ e
        _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_smul]; rfl)
    have m := mul_le_mul_of_nonneg_right b v0.le
    have f : (2*‖v‖)⁻¹*‖x.1-x'.1‖*‖v‖ = ‖x.1-x'.1‖/2 := by field_simp
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
    linarith
  have fr : finrank ℝ Q+2 = finrank ℝ E := by
    have a : finrank ℂ Q+1 = finrank ℂ E := Module.Dual.finrank_ker_add_one_of_ne_zero fun h => hv' (by
      exact LinearMap.congr_fun h v')
    rw [finrank_real_of_complex Q, finrank_real_of_complex E, ← a]; ring
  have : FiniteDimensional ℝ Q := FiniteDimensional.complexToReal Q
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have dim : dimH S ≤ finrank ℝ Q := by
    calc dimH S = dimH (Subtype.val '' (univ : Set S)) := by rw [image_univ, Subtype.range_coe]
      _ ≤ dimH (univ : Set S) := LipschitzWith.subtypeVal S |>.dimH_image_le _
      _ ≤ dimH ((fun x : S => P x) '' univ) := anti.le_dimH_image _
      _ ≤ dimH (univ : Set Q) := dimH_mono (subset_univ _)
      _ = _ := Real.dimH_univ_eq_finrank Q
  have h := hausdorffMeasure_of_dimH_lt (d := (finrank ℝ Q : ℝ≥0)+1) (s := S) (dim.trans_lt (by
    exact_mod_cast Nat.lt_succ_self _))
  have e : (((finrank ℝ Q : ℝ≥0)+1 : ℝ≥0) : ℝ) = (finrank ℝ E : ℝ)-1 := by
    rw [← fr]; push_cast; ring
  rw [e] at h
  exact h

/-- Iterated derivatives in the directions of a basis. -/
def along {κ : Type} (b : κ → E) (f : E → ℂ) : List κ → E → ℂ
  | [] => f
  | i :: L => fun z => fderiv ℂ (along b f L) z (b i)

theorem along_smooth {κ : Type} (b : κ → E) {f : E → ℂ} {z : E} (h : ContDiffAt ℂ ∞ f z) (L : List κ) :
    ContDiffAt ℂ ∞ (along b f L) z := by
  induction L with
  | nil => exact h
  | cons i L ih => exact (ih.fderiv_right (by simp)).clm_apply contDiffAt_const

/-- A holomorphic function whose derivatives all vanish at a point is zero near it. -/
theorem jets_zero {κ : Type} [Fintype κ] (b : Basis κ ℂ E) {f : E → ℂ} {U : Set E} (oU : IsOpen U)
    (hf : ∀ z ∈ U, ContDiffAt ℂ ∞ f z) {y : E} (hy : y ∈ U) (h : ∀ L, along b f L y = 0) : ∀ᶠ z in 𝓝 y, f z = 0 := by
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.mp oU y hy
  filter_upwards [ball_mem_nhds y r0] with x hx
  let w := x-y
  let φ (L : List κ) (t : ℂ) : ℂ := along b f L (y+t • w)
  let V := (fun t : ℂ => y+t • w) ⁻¹' ball y r
  have oV : IsOpen V := isOpen_ball.preimage (by fun_prop)
  have cV : IsPreconnected V := by
    have : V = {t : ℂ | ‖t‖*‖w‖ < r} := by
      ext t
      change y+t • w ∈ ball y r ↔ _
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]; rfl
    rw [this]
    refine Convex.isPreconnected ?_
    have c : ConvexOn ℝ univ fun t : ℂ => ‖w‖*‖t‖ := (convexOn_univ_norm (E := ℂ)).smul (norm_nonneg w)
    simpa [mul_comm] using c.convex_lt r
  have in0 : (0 : ℂ) ∈ V := by change y+(0 : ℂ) • w ∈ ball y r; simpa using r0
  have in1 : (1 : ℂ) ∈ V := by change y+(1 : ℂ) • w ∈ ball y r; simpa [w] using hx
  have sφ (L) {t : ℂ} (ht : t ∈ V) : ContDiffAt ℂ ∞ (φ L) t :=
    (along_smooth b (hf _ (hr ht)) L).comp t (by fun_prop)
  have split (D : E →L[ℂ] ℂ) : D w = ∑ i, b.repr w i*D (b i) := by
    conv_lhs => rw [← b.sum_repr w]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have step (L) : deriv (φ L) =ᶠ[𝓝 0] fun t => ∑ i, b.repr w i*φ (i :: L) t := by
    filter_upwards [oV.mem_nhds in0] with t ht
    have d := ((along_smooth b (hf _ (hr ht)) L).differentiableAt (by simp)).hasFDerivAt
    have a : HasDerivAt (fun t : ℂ => y+t • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add y
    rw [show deriv (φ L) t = _ from (d.comp_hasDerivAt t a).deriv]
    exact split _
  have all (k : ℕ) : ∀ L, iteratedDeriv k (φ L) 0 = 0 := by
    induction k with
    | zero =>
      intro L
      rw [iteratedDeriv_zero]
      simp only [φ, zero_smul, add_zero]
      exact h L
    | succ k ih =>
      intro L
      have s (i) : ContDiffAt ℂ k (φ (i :: L)) 0 := (sφ (i :: L) in0).of_le (by exact_mod_cast le_top)
      rw [iteratedDeriv_succ', (step L).iteratedDeriv_eq, iteratedDeriv_fun_sum fun i _ => contDiffAt_const.mul (s i)]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [iteratedDeriv_const_mul _ (s i), ih, mul_zero]
  have an : AnalyticOnNhd ℂ (φ []) V :=
    DifferentiableOn.analyticOnNhd (fun t ht => ((sφ [] ht).differentiableAt (by simp)).differentiableWithinAt) oV
  have top : analyticOrderAt (φ []) 0 = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.mpr fun n => ?_
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (an 0 in0)).mpr fun i _ => all i []
  have z := an.eqOn_zero_of_preconnected_of_eventuallyEq_zero cV in0 (analyticOrderAt_eq_top.mp top) in1
  simpa [φ, along, w] using z

/-- The zeros of a holomorphic function at which it is not locally zero are small. -/
theorem zeros_small {f : E → ℂ} {U : Set E} (oU : IsOpen U) (hf : ∀ z ∈ U, ContDiffAt ℂ ∞ f z) :
    Small {z | z ∈ U ∧ f z = 0 ∧ ¬ ∀ᶠ y in 𝓝 z, f y = 0} := by
  let b := Module.finBasis ℂ E
  let S (L : List (Fin (finrank ℂ E))) : Set E := {z | z ∈ U ∧ along b f L z = 0 ∧ fderiv ℂ (along b f L) z ≠ 0}
  have sS (L) : Small (S L) := Small.of_local fun z hz => by
    obtain ⟨u, hu, s⟩ := level_small ((along_smooth b (hf z hz.1) L).of_le (by simp)) hz.2.2
    exact ⟨u, hu, s.mono fun x hx => ⟨hx.1.2.1, hx.2⟩⟩
  refine (Small.iUnion sS).mono fun z ⟨hz, z0, nz⟩ => ?_
  by_contra k
  rw [mem_iUnion] at k
  push Not at k
  refine nz (jets_zero b oU hf hz fun L => ?_)
  induction L with
  | nil => exact z0
  | cons i L ih =>
    by_contra m
    refine k L ⟨hz, ih, fun d => m ?_⟩
    change fderiv ℂ (along b f L) z (b i) = 0
    rw [d]; rfl

theorem along_zero {κ : Type} (b : κ → E) {f : E → ℂ} {z : E} (h : ∀ᶠ y in 𝓝 z, f y = 0) (L : List κ) :
    ∀ᶠ y in 𝓝 z, along b f L y = 0 := by
  induction L with
  | nil => exact h
  | cons i L ih =>
    filter_upwards [ih.eventually_nhds] with y hy
    have e : along b f L =ᶠ[𝓝 y] fun _ => 0 := hy
    change fderiv ℂ (along b f L) y (b i) = 0
    rw [e.fderiv_eq, fderiv_fun_const]; rfl

/-- The identity theorem. -/
theorem zero_spread {f : E → ℂ} {U : Set E} (oU : IsOpen U) (cU : IsPreconnected U)
    (hf : ∀ z ∈ U, ContDiffAt ℂ ∞ f z) {x : E} (hx : x ∈ U) (h : ∀ᶠ y in 𝓝 x, f y = 0) : ∀ z ∈ U, f z = 0 := by
  let b := Module.finBasis ℂ E
  let u : Set E := {z | ∀ᶠ y in 𝓝 z, f y = 0}
  have ou : IsOpen u := isOpen_setOfPred_eventually_nhds
  have sub : U ⊆ u := cU.subset_of_closure_inter_subset ou ⟨x, hx, h⟩ fun z hz => by
    obtain ⟨cz, zU⟩ := hz
    refine jets_zero b oU hf zU fun L => ?_
    have c := (along_smooth b (hf z zU) L).continuousAt
    have : (𝓝[u] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp cz
    refine tendsto_nhds_unique (c.tendsto.mono_left (nhdsWithin_le_nhds (s := u))) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (along_zero b hy L).self_of_nhds.symm
  exact fun z hz => (sub hz).self_of_nhds
end HarmonicMaps
