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

public import LeanK6.SphereIntegrality.HarmonicMaps.Pair
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The Lipschitz estimate for random steps

A function of two points which is at most its average for all couplings of the
steps of length `h` is at most linear in the distance up to `h`. The proof is by
the coupling by reflection of the short steps for points at distance at least
`8h`, and by a coupling which meets with a positive probability for closer
points. -/
noncomputable section
namespace HarmonicMaps
open MeasureTheory Set Metric RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The reflection of the short vectors. -/
def turn (e ζ : E) : E := if ‖ζ‖ ≤ 1 then ζ-(2*⟪e, ζ⟫) • e else ζ

theorem turn_meas (e : E) : Measurable (turn e) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) (Continuous.measurable (by fun_prop)) measurable_id

theorem turn_norm {e : E} (he : ‖e‖ = 1) (ζ : E) : ‖turn e ζ‖ = ‖ζ‖ := by
  rw [turn]
  split_ifs with h
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [@norm_sub_sq_real, norm_smul, he, inner_smul_right, real_inner_comm e ζ, Real.norm_eq_abs, mul_one, sq_abs]; ring
  · rfl

/-- Hypotheses on the steps at points of `V` in the Lipschitz estimate. -/
structure Steps (h R C c : ℝ) (ν : E → Measure E) (σ : E → E →L[ℝ] E) (V : Set E) : Prop where
  prob : ∀ x ∈ V, IsProbabilityMeasure (ν x)
  supp : ∀ x ∈ V, ∀ᵐ ζ ∂ν x, ‖ζ‖ ≤ R
  mean : ∀ x ∈ V, ∀ l : E →L[ℝ] ℝ, ∫ ζ, l ζ ∂ν x ≤ C*h*‖l‖
  turned : ∀ x ∈ V, ∀ x' ∈ V, ∀ e : E, ‖e‖ = 1 → ∃ ω : Measure E, ω ≤ ν x ∧ ω.map (turn e) ≤ ν x' ∧
    1-C*h ≤ ω.real univ ∧ c ≤ ∫ ζ, (if ‖ζ‖ ≤ 1 then ⟪e, ζ⟫^2 else 0) ∂ω ∧
    ∀ (f : E → ℝ) (L : ℝ), Measurable f → (∀ ζ, ‖ζ‖ ≤ R → |f ζ| ≤ L) → (∀ ζ, f (-ζ) = -f ζ) → |∫ ζ, f ζ ∂ω| ≤ C*h*L
  meet : ∀ x ∈ V, ∀ x' ∈ V, ‖x-x'‖ ≤ 8*h → ∃ (ω : Measure E) (a b : E → E), Measurable a ∧ Measurable b ∧
    ω.map a ≤ ν x ∧ ω.map b ≤ ν x' ∧ c ≤ ω.real univ ∧ ∀ s, x+h • σ x (a s) = x'+h • σ x' (b s)

theorem norm_add_le_of {e : E} (he : ‖e‖ = 1) {s : ℝ} (s0 : 0 < s) (u : E) :
    ‖s • e+u‖ ≤ s+⟪e, u⟫+‖u‖^2/(2*s) := by
  have h : ‖s • e+u‖^2 = s^2+2*s*⟪e, u⟫+‖u‖^2 := by
    rw [@norm_add_sq_real, norm_smul, he, inner_smul_left, Real.norm_eq_abs, mul_one, sq_abs]; simp; ring
  have b : -‖u‖ ≤ ⟪e, u⟫ := by
    have := abs_le.mp (abs_real_inner_le_norm e u)
    rw [he, one_mul] at this; exact this.1
  have e₁ : s+⟪e, u⟫+‖u‖^2/(2*s) = (s^2+(s^2+2*s*⟪e, u⟫+‖u‖^2))/(2*s) := by field_simp; ring
  have nn : 0 ≤ s+⟪e, u⟫+‖u‖^2/(2*s) := by
    rw [e₁]
    refine div_nonneg ?_ (by positivity)
    nlinarith [sq_nonneg (s-‖u‖), norm_nonneg u]
  refine abs_le_of_sq_le_sq' ?_ nn |>.2
  rw [h]
  have : (s+⟪e, u⟫+‖u‖^2/(2*s))^2 = s^2+2*s*⟪e, u⟫+‖u‖^2+(⟪e, u⟫+‖u‖^2/(2*s))^2 := by field_simp; ring
  rw [this]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem turn_neg (e ζ : E) : turn e (-ζ) = -turn e ζ := by
  rw [turn, turn, norm_neg]
  split_ifs with h
  · rw [inner_neg_right]; module
  · rfl

theorem int_bdd {η : Measure (E × E)} [IsFiniteMeasure η] {R : ℝ} (hη : ∀ᵐ ζ ∂η, ‖ζ.1‖ ≤ R ∧ ‖ζ.2‖ ≤ R) {G : E × E → ℝ}
    (cG : Continuous G) : Integrable G η := by
  obtain ⟨K, hK⟩ := ((isCompact_closedBall (0 : E) R).prod (isCompact_closedBall (0 : E) R)).exists_bound_of_continuousOn
    cG.continuousOn
  exact Integrable.of_bound cG.aestronglyMeasurable K (hη.mono fun ζ hζ => hK ζ
    ⟨mem_closedBall_zero_iff.mpr hζ.1, mem_closedBall_zero_iff.mpr hζ.2⟩)

theorem int_bdd₁ {η : Measure E} [IsFiniteMeasure η] {R : ℝ} (hη : ∀ᵐ ζ ∂η, ‖ζ‖ ≤ R) {G : E → ℝ}
    (cG : Continuous G) : Integrable G η := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn cG.continuousOn
  exact Integrable.of_bound cG.aestronglyMeasurable K (hη.mono fun ζ hζ => hK ζ (mem_closedBall_zero_iff.mpr hζ))

/-- The mean square of a step. -/
theorem second {η : Measure E} [IsProbabilityMeasure η] {R C h : ℝ} (hη : ∀ᵐ ζ ∂η, ‖ζ‖ ≤ R) (h0 : 0 < h) (R0 : 0 ≤ R) (C0 : 0 ≤ C)
    (mean : ∀ l : E →L[ℝ] ℝ, ∫ ζ, l ζ ∂η ≤ C*h*‖l‖) {u : E} (hu : ‖u‖ ≤ 1/2) {A : E →L[ℝ] E} (nA : ‖A‖ ≤ 2) :
    ∫ ζ, ‖u+h • A ζ‖^2 ∂η ≤ ‖u‖^2+(2*C+4*R^2)*h^2 := by
  let l : E →L[ℝ] ℝ := (innerSL ℝ u).comp A
  have nl : ‖l‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    calc ‖u‖*‖A‖ ≤ 1/2*2 := by gcongr
      _ = 1 := by norm_num
  have h₁ : ∫ ζ, ‖u+h • A ζ‖^2 ∂η ≤ ∫ ζ, ((‖u‖^2+4*R^2*h^2)+(2*h)*l ζ) ∂η := by
    refine integral_mono_ae (int_bdd₁ hη (by fun_prop)) ((integrable_const _).add ((int_bdd₁ hη l.continuous).const_mul _)) ?_
    filter_upwards [hη] with ζ hζ
    have e : ‖u+h • A ζ‖^2 = ‖u‖^2+2*h*l ζ+h^2*‖A ζ‖^2 := by
      rw [@norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
      change _ = _+2*h*⟪u, A ζ⟫+_
      ring
    have : ‖A ζ‖ ≤ 2*R := (A.le_opNorm _).trans (by gcongr)
    have : ‖A ζ‖^2 ≤ (2*R)^2 := by gcongr
    have : h^2*‖A ζ‖^2 ≤ h^2*(2*R)^2 := by gcongr
    rw [e]; linarith
  rw [integral_add (integrable_const _) ((int_bdd₁ hη l.continuous).const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at h₁
  have : 2*h*∫ ζ, l ζ ∂η ≤ 2*h*(C*h*1) := by
    gcongr
    exact (mean l).trans (by gcongr)
  linarith

set_option maxHeartbeats 800000 in
/-- The coupling by reflection for points which are not close: the distance does
not grow and its square grows. -/
theorem far {h R C c C₀ : ℝ} (h0 : 0 < h) (R1 : 1 ≤ R) (C0 : 0 ≤ C) (C₀0 : 0 ≤ C₀) {x x' : E} {A A' B : E →L[ℝ] E}
    (hρ : 8*h ≤ ‖x-x'‖) (ρ1 : ‖x-x'‖ ≤ 1) (nA : ‖A‖ ≤ 2) (nB : ‖B‖ ≤ 2) (AB : ∀ y, A (B y) = y) (dA : ‖A-A'‖ ≤ C₀*‖x-x'‖)
    (nA' : ‖A'‖ ≤ 2) {ω : Measure E} {κ : Measure (E × E)} [IsFiniteMeasure ω] [IsFiniteMeasure κ]
    (sω : ∀ᵐ ζ ∂ω, ‖ζ‖ ≤ R) (sκ : ∀ᵐ ζ ∂κ, ‖ζ.1‖ ≤ R ∧ ‖ζ.2‖ ≤ R) (mass : κ.real univ = 1-ω.real univ) (low : 1-C*h ≤ ω.real univ)
    (big : c ≤ ∫ ζ, (if ‖ζ‖ ≤ 1 then ⟪‖B (x-x')‖⁻¹ • B (x-x'), ζ⟫^2 else 0) ∂ω)
    (odd : ∀ (f : E → ℝ) (L : ℝ), Measurable f → (∀ ζ, ‖ζ‖ ≤ R → |f ζ| ≤ L) → (∀ ζ, f (-ζ) = -f ζ) → |∫ ζ, f ζ ∂ω| ≤ C*h*L) :
    ∫ ζ, ‖x+h • A ζ.1-(x'+h • A' ζ.2)‖ ∂(ω.map (fun ζ => (ζ, turn (‖B (x-x')‖⁻¹ • B (x-x')) ζ))+κ) ≤
        ‖x-x'‖+(C*(4+C₀*R)+(C₀*R)^2+4*R*C)*h^2 ∧
      ‖x-x'‖^2+(c/2-(2*C*(4+C₀*R)+8*R*C+(C₀*R)^2)*‖x-x'‖)*h^2 ≤
        ∫ ζ, ‖x+h • A ζ.1-(x'+h • A' ζ.2)‖^2 ∂(ω.map (fun ζ => (ζ, turn (‖B (x-x')‖⁻¹ • B (x-x')) ζ))+κ) := by
  set v := x-x' with hv
  set ρ := ‖v‖ with hρd
  have ρ0 : 0 < ρ := by linarith
  have R0 : 0 < R := by linarith
  set n := ‖B v‖ with hn
  have n₁ : ρ ≤ 2*n := by
    have := (A.le_opNorm (B v)).trans (mul_le_mul_of_nonneg_right nA (norm_nonneg _))
    rwa [AB] at this
  have n₂ : n ≤ 2*ρ := (B.le_opNorm v).trans (mul_le_mul_of_nonneg_right nB (norm_nonneg _))
  have n0 : 0 < n := by linarith
  set e' := n⁻¹ • B v with he'
  have ne' : ‖e'‖ = 1 := by rw [he', norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos n0, inv_mul_cancel₀ n0.ne']
  set e := ρ⁻¹ • v with he
  have ne : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ρ0, inv_mul_cancel₀ ρ0.ne']
  have ve : v = ρ • e := by rw [he, smul_inv_smul₀ ρ0.ne']
  let t := ρ/n
  have t0 : 0 < t := div_pos ρ0 n0
  have t₁ : t ≤ 2 := (div_le_iff₀ n0).mpr n₁
  have t₂ : 1/2 ≤ t := (le_div_iff₀ n0).mpr (by linarith)
  have Ae : A e' = t • e := by
    rw [he', map_smul, AB, ve, smul_smul]; congr 1; simp only [t]; ring
  clear_value e e' t
  let a (ζ : E) : ℝ := if ‖ζ‖ ≤ 1 then 2*⟪e', ζ⟫*t else 0
  let w (ζ : E) : E := (A-A') (turn e' ζ)
  let f (ζ : E) : ℝ := a ζ+⟪e, w ζ⟫
  have split (ζ : E) : A ζ-A' (turn e' ζ) = a ζ • e+w ζ := by
    simp only [a, w, turn]
    split_ifs with h1
    · simp only [_root_.sub_apply, map_sub, map_smul, Ae]; module
    · simp only [_root_.sub_apply]; module
  have ma : Measurable a := Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (Continuous.measurable (by fun_prop)) measurable_const
  have mw : Measurable w := (A-A').continuous.measurable.comp (turn_meas e')
  have mf : Measurable f := ma.add (Continuous.measurable (by fun_prop : Continuous fun y : E => ⟪e, y⟫) |>.comp mw)
  have ba (ζ : E) : |a ζ| ≤ 4 := by
    simp only [a]
    split_ifs with h1
    · have := (abs_real_inner_le_norm e' ζ).trans_eq (by rw [ne', one_mul])
      rw [abs_mul, abs_mul, abs_of_pos t0, abs_two]
      nlinarith [abs_nonneg ⟪e', ζ⟫]
    · simp
  have bw (ζ : E) (hζ : ‖ζ‖ ≤ R) : ‖w ζ‖ ≤ C₀*R*ρ := by
    refine ((A-A').le_opNorm _).trans ?_
    rw [turn_norm ne']
    calc ‖A-A'‖*‖ζ‖ ≤ (C₀*ρ)*R := by gcongr
      _ = C₀*R*ρ := by ring
  have bf (ζ : E) (hζ : ‖ζ‖ ≤ R) : |f ζ| ≤ 4+C₀*R := by
    have h₁ := (abs_real_inner_le_norm e (w ζ)).trans_eq (by rw [ne, one_mul])
    have h₂ := bw ζ hζ
    have h₃ : C₀*R*ρ ≤ C₀*R := mul_le_of_le_one_right (by positivity) ρ1
    exact (abs_add_le _ _).trans (add_le_add (ba ζ) (h₁.trans (h₂.trans h₃)))
  have oddf (ζ : E) : f (-ζ) = -f ζ := by
    simp only [f, a, w, turn_neg, map_neg, inner_neg_right, norm_neg]
    split_ifs <;> ring
  have If := odd f _ mf bf oddf
  set m := ω.real univ with hm
  have m1 : m ≤ 1 := by
    have : 0 ≤ κ.real univ := measureReal_nonneg
    linarith
  have m0 : 0 ≤ m := measureReal_nonneg
  let q (ζ : E) : E × E := (ζ, turn e' ζ)
  have mq : Measurable q := measurable_id.prodMk (turn_meas e')
  let Z (ζ : E × E) : E := x+h • A ζ.1-(x'+h • A' ζ.2)
  have cZ : Continuous Z := by simp only [Z]; fun_prop
  have eZ (ζ : E × E) : Z ζ = v+h • (A ζ.1-A' ζ.2) := by simp only [Z, hv]; module
  have qZ (ζ : E) : Z (q ζ) = (ρ+h*a ζ) • e+h • w ζ := by
    rw [eZ]; change v+h • (A ζ-A' (turn e' ζ)) = _
    rw [split, ve]; module
  have dZ (ζ : E × E) (h₁ : ‖ζ.1‖ ≤ R) (h₂ : ‖ζ.2‖ ≤ R) : ‖h • (A ζ.1-A' ζ.2)‖ ≤ 4*R*h := by
    have a₁ : ‖A ζ.1‖ ≤ 2*R := (A.le_opNorm _).trans (by gcongr)
    have a₂ : ‖A' ζ.2‖ ≤ 2*R := (A'.le_opNorm _).trans (by gcongr)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
    have := norm_sub_le (A ζ.1) (A' ζ.2)
    nlinarith
  have up (ζ : E × E) (h₁ : ‖ζ.1‖ ≤ R) (h₂ : ‖ζ.2‖ ≤ R) : ‖Z ζ‖ ≤ ρ+4*R*h := by
    rw [eZ]; exact (norm_add_le _ _).trans (add_le_add le_rfl (dZ ζ h₁ h₂))
  have lo (ζ : E × E) (h₁ : ‖ζ.1‖ ≤ R) (h₂ : ‖ζ.2‖ ≤ R) : ρ^2-8*R*ρ*h ≤ ‖Z ζ‖^2 := by
    have l₁ : ρ-4*R*h ≤ ‖Z ζ‖ := by
      have := norm_sub_le (Z ζ) (h • (A ζ.1-A' ζ.2))
      rw [eZ, add_sub_cancel_right, ← eZ] at this
      linarith [dZ ζ h₁ h₂]
    nlinarith [sq_nonneg (‖Z ζ‖-ρ)]
  have sq : ∀ᵐ ζ ∂ω.map q, ‖ζ.1‖ ≤ R ∧ ‖ζ.2‖ ≤ R := by
    have cl : IsClosed {ζ : E × E | ‖ζ.1‖ ≤ R ∧ ‖ζ.2‖ ≤ R} := by
      refine IsClosed.and ?_ ?_ <;> exact isClosed_le (by fun_prop) (by fun_prop)
    refine (ae_map_iff mq.aemeasurable cl.measurableSet).mpr ?_
    filter_upwards [sω] with ζ hζ
    exact ⟨hζ, by rw [turn_norm ne']; exact hζ⟩
  have : IsFiniteMeasure (ω.map q) := Measure.isFiniteMeasure_map ω q
  have int {η : Measure (E × E)} [IsFiniteMeasure η] (hη : ∀ᵐ ζ ∂η, ‖ζ.1‖ ≤ R ∧ ‖ζ.2‖ ≤ R) {G : E × E → ℝ}
      (cG : Continuous G) : Integrable G η := by
    obtain ⟨K, hK⟩ := ((isCompact_closedBall (0 : E) R).prod (isCompact_closedBall (0 : E) R)).exists_bound_of_continuousOn
      cG.continuousOn
    exact Integrable.of_bound cG.aestronglyMeasurable K (hη.mono fun ζ hζ => hK ζ
      ⟨mem_closedBall_zero_iff.mpr hζ.1, mem_closedBall_zero_iff.mpr hζ.2⟩)
  have intω {g : E → ℝ} (mg : Measurable g) {K : ℝ} (hK : ∀ ζ, ‖ζ‖ ≤ R → |g ζ| ≤ K) : Integrable g ω :=
    Integrable.of_bound mg.aestronglyMeasurable K (sω.mono fun ζ hζ => hK ζ hζ)
  have pull {G : E × E → ℝ} (cG : Continuous G) : ∫ ζ, G ζ ∂(ω.map q+κ) = ∫ ζ, G (q ζ) ∂ω+∫ ζ, G ζ ∂κ := by
    rw [integral_add_measure (int sq cG) (int sκ cG), integral_map mq.aemeasurable cG.aestronglyMeasurable]
  have intq {G : E × E → ℝ} (cG : Continuous G) : Integrable (fun ζ => G (q ζ)) ω :=
    (integrable_map_measure cG.aestronglyMeasurable mq.aemeasurable).mp (int sq cG)
  have if' : Integrable f ω := intω mf bf
  constructor
  · change ∫ ζ, ‖Z ζ‖ ∂(ω.map q+κ) ≤ _
    rw [pull cZ.norm]
    have h₁ : ∫ ζ, ‖Z (q ζ)‖ ∂ω ≤ ∫ ζ, ((ρ+h^2*(C₀*R)^2)+h*f ζ) ∂ω := by
      refine integral_mono_ae (intq cZ.norm) ((integrable_const _).add (if'.const_mul h)) ?_
      filter_upwards [sω] with ζ hζ
      have b₁ := ba ζ
      have b₂ := bw ζ hζ
      have s0 : ρ/2 ≤ ρ+h*a ζ := by
        have := (abs_le.mp b₁).1
        nlinarith
      have := norm_add_le_of ne (by linarith : 0 < ρ+h*a ζ) (h • w ζ)
      rw [← qZ, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos h0] at this
      refine this.trans ?_
      have q₁ : (h*‖w ζ‖)^2/(2*(ρ+h*a ζ)) ≤ h^2*(C₀*R)^2 := by
        rw [div_le_iff₀ (by linarith)]
        have : (h*‖w ζ‖)^2 ≤ (h*(C₀*R*ρ))^2 := by gcongr
        have : (h*(C₀*R*ρ))^2 = h^2*(C₀*R)^2*(ρ*ρ) := by ring
        have : h^2*(C₀*R)^2*(ρ*ρ) ≤ h^2*(C₀*R)^2*(2*(ρ+h*a ζ)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        linarith
      simp only [f]
      linarith
    rw [integral_add (integrable_const _) (if'.const_mul h), integral_const, integral_const_mul, smul_eq_mul] at h₁
    have h₂ : ∫ ζ, ‖Z ζ‖ ∂κ ≤ (1-m)*(ρ+4*R*h) := by
      refine (integral_mono_ae (int sκ cZ.norm) (integrable_const (ρ+4*R*h)) ?_).trans_eq ?_
      · filter_upwards [sκ] with ζ hζ using up ζ hζ.1 hζ.2
      · rw [integral_const, mass, smul_eq_mul]
    have h₃ := (abs_le.mp If).2
    have h₄ : h*∫ ζ, f ζ ∂ω ≤ h*(C*h*(4+C₀*R)) := by gcongr
    have h₅ : (1-m)*(4*R*h) ≤ C*h*(4*R*h) := by gcongr; linarith
    have h₆ : m*(h^2*(C₀*R)^2) ≤ h^2*(C₀*R)^2 := mul_le_of_le_one_left (by positivity) m1
    rw [← hm] at h₁
    nlinarith
  · change _ ≤ ∫ ζ, ‖Z ζ‖^2 ∂(ω.map q+κ)
    have cZ2 : Continuous fun ζ => ‖Z ζ‖^2 := cZ.norm.pow 2
    rw [pull cZ2]
    let g (ζ : E) : ℝ := if ‖ζ‖ ≤ 1 then ⟪e', ζ⟫^2 else 0
    have mg : Measurable g := Measurable.ite (measurableSet_le measurable_norm measurable_const)
      (Continuous.measurable (by fun_prop)) measurable_const
    have bg (ζ : E) : |g ζ| ≤ 1 := by
      simp only [g]
      split_ifs with h1
      · have := (abs_real_inner_le_norm e' ζ).trans_eq (by rw [ne', one_mul])
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (this.trans h1)
      · simp
    have ig : Integrable g ω := intω mg fun ζ _ => bg ζ
    have h₁ : ∫ ζ, ((ρ^2-h^2*(C₀*R*ρ)^2)+(2*h*ρ*f ζ+h^2/2*g ζ)) ∂ω ≤ ∫ ζ, ‖Z (q ζ)‖^2 ∂ω := by
      refine integral_mono_ae ((integrable_const _).add ((if'.const_mul _).add (ig.const_mul _))) (intq cZ2) ?_
      filter_upwards [sω] with ζ hζ
      have b₂ := bw ζ hζ
      have e₁ : ‖Z (q ζ)‖^2 = ρ^2+2*h*ρ*f ζ+h^2*‖a ζ • e+w ζ‖^2 := by
        have : Z (q ζ) = ρ • e+h • (a ζ • e+w ζ) := by rw [qZ]; module
        have i : ⟪e, a ζ • e+w ζ⟫ = f ζ := by
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, ne]; simp only [f]; ring
        rw [this, @norm_add_sq_real, norm_smul ρ e, norm_smul h, ne, real_inner_smul_left, real_inner_smul_right, i,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
        ring
      have e₂ : (a ζ)^2/2-(C₀*R*ρ)^2 ≤ ‖a ζ • e+w ζ‖^2 := by
        have t₁ := norm_sub_le (a ζ • e+w ζ) (w ζ)
        rw [add_sub_cancel_right, norm_smul, ne, mul_one, Real.norm_eq_abs] at t₁
        have t₂ : (a ζ)^2 ≤ (‖a ζ • e+w ζ‖+‖w ζ‖)^2 := by rw [← sq_abs (a ζ)]; gcongr
        have t₃ : ‖w ζ‖^2 ≤ (C₀*R*ρ)^2 := by gcongr
        nlinarith [sq_nonneg (‖a ζ • e+w ζ‖-‖w ζ‖)]
      have e₃ : g ζ ≤ (a ζ)^2 := by
        simp only [g, a]
        split_ifs with h1
        · have : 1 ≤ (2*t)^2 := by nlinarith
          nlinarith [sq_nonneg ⟪e', ζ⟫]
        · simp
      rw [e₁]
      have : h^2*(g ζ/2-(C₀*R*ρ)^2) ≤ h^2*‖a ζ • e+w ζ‖^2 := by gcongr; linarith
      linarith
    have i₂ : Integrable (fun ζ => 2*h*ρ*f ζ+h^2/2*g ζ) ω := (if'.const_mul _).add (ig.const_mul _)
    rw [integral_add (integrable_const _) i₂, integral_add (if'.const_mul _) (ig.const_mul _), integral_const, integral_const_mul, integral_const_mul, smul_eq_mul] at h₁
    have h₂ : (1-m)*(ρ^2-8*R*ρ*h) ≤ ∫ ζ, ‖Z ζ‖^2 ∂κ := by
      refine Eq.trans_le ?_ (integral_mono_ae (integrable_const (ρ^2-8*R*ρ*h)) (int sκ cZ2) ?_)
      · rw [integral_const, mass, smul_eq_mul]
      · filter_upwards [sκ] with ζ hζ using lo ζ hζ.1 hζ.2
    have h₃ : 2*h*ρ*(-(C*h*(4+C₀*R))) ≤ 2*h*ρ*∫ ζ, f ζ ∂ω := by
      have := (abs_le.mp If).1
      gcongr
    have h₄ : h^2/2*c ≤ h^2/2*∫ ζ, g ζ ∂ω := by gcongr
    have h₅ : (1-m)*(8*R*ρ*h) ≤ C*h*(8*R*ρ*h) := by gcongr; linarith
    have h₆ : m*(h^2*(C₀*R*ρ)^2) ≤ h^2*(C₀*R)^2*ρ := by
      have : m*(h^2*(C₀*R*ρ)^2) ≤ h^2*(C₀*R*ρ)^2 := mul_le_of_le_one_left (by positivity) m1
      have : h^2*(C₀*R*ρ)^2 = h^2*(C₀*R)^2*(ρ*ρ) := by ring
      have : h^2*(C₀*R)^2*(ρ*ρ) ≤ h^2*(C₀*R)^2*ρ :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      linarith
    rw [← hm] at h₁
    nlinarith
end HarmonicMaps
