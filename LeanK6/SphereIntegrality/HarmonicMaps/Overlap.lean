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

public import LeanK6.SphereIntegrality.HarmonicMaps.Stride
public import LeanK6.SphereIntegrality.HarmonicMaps.Pair

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The coupling of two densities along an isometry -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A probability density with support in a ball. -/
structure Dens (R : ℝ) (q : E → ℝ) : Prop where
  meas : Continuous q
  nonneg : ∀ ζ, 0 ≤ q ζ
  off : ∀ ζ, R < ‖ζ‖ → q ζ = 0
  one : ∫ ζ, q ζ = 1

theorem Dens.int {R : ℝ} {q : E → ℝ} (h : Dens R q) : Integrable q :=
  h.meas.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : E) R) fun ζ hζ => h.off ζ (by simpa using hζ))

theorem Dens.prob {R : ℝ} {q : E → ℝ} (h : Dens R q) : IsProbabilityMeasure (dense q) :=
  ⟨by rw [dense_univ h.int h.nonneg, h.one, ENNReal.ofReal_one]⟩

theorem Dens.supp {R : ℝ} {q : E → ℝ} (h : Dens R q) : ∀ᵐ ζ ∂dense q, ‖ζ‖ ≤ R := by
  rw [dense, ae_withDensity_iff h.meas.measurable.ennreal_ofReal]
  refine .of_forall fun ζ hζ => ?_
  by_contra no
  rw [not_le] at no
  simp only [h.off ζ no, ENNReal.ofReal_zero, ne_eq, not_true] at hζ

/-- The common part of two densities along an isometry. -/
def lapQ (q q' : E → ℝ) (P : E ≃ₗᵢ[ℝ] E) (ζ : E) : ℝ := min (q ζ) (q' (P ζ))

theorem lapQ_cont {R : ℝ} {q q' : E → ℝ} (h : Dens R q) (h' : Dens R q') (P : E ≃ₗᵢ[ℝ] E) : Continuous (lapQ q q' P) :=
  h.meas.min (h'.meas.comp P.continuous)

theorem lapQ_nonneg {R : ℝ} {q q' : E → ℝ} (h : Dens R q) (h' : Dens R q') (P : E ≃ₗᵢ[ℝ] E) (ζ : E) : 0 ≤ lapQ q q' P ζ :=
  le_min (h.nonneg _) (h'.nonneg _)

theorem lapQ_off {R : ℝ} {q q' : E → ℝ} (h : Dens R q) (h' : Dens R q') (P : E ≃ₗᵢ[ℝ] E) (ζ : E) (hζ : R < ‖ζ‖) : lapQ q q' P ζ = 0 :=
  le_antisymm ((min_le_left _ _).trans_eq (h.off ζ hζ)) (lapQ_nonneg h h' P ζ)

theorem lapQ_int {R : ℝ} {q q' : E → ℝ} (h : Dens R q) (h' : Dens R q') (P : E ≃ₗᵢ[ℝ] E) : Integrable (lapQ q q' P) :=
  (lapQ_cont h h' P).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : E) R) fun ζ hζ => lapQ_off h h' P ζ (by simpa using hζ))

theorem exists_overlap {R : ℝ} {q q' : E → ℝ} (h : Dens R q) (h' : Dens R q') (P : E ≃ₗᵢ[ℝ] E) : ∃ π : Measure (E × E), IsProbabilityMeasure π ∧
    π.map Prod.fst = dense q ∧ π.map Prod.snd = dense q' ∧ (∀ᵐ x ∂π, ‖x.1‖ ≤ R ∧ ‖x.2‖ ≤ R) ∧ ∀ (F : E × E → ℝ) (M : ℝ), Continuous F →
      (∀ x, ‖x.1‖ ≤ R → ‖x.2‖ ≤ R → |F x| ≤ M) → |∫ x, F x ∂π-∫ ζ, lapQ q q' P ζ*F (ζ, P ζ)| ≤ M*(1-∫ ζ, lapQ q q' P ζ) := by
  have p₁ := h.prob
  have p₂ := h'.prob
  have cl := lapQ_cont h h' P
  have l0 := lapQ_nonneg h h' P
  let ω := dense (lapQ q q' P)
  have uω : ω univ = ENNReal.ofReal (∫ ζ, lapQ q q' P ζ) := dense_univ (lapQ_int h h' P) l0
  have le₁ : ω ≤ dense q := withDensity_mono (.of_forall fun ζ => ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have fω : IsFiniteMeasure ω := ⟨by rw [uω]; exact ENNReal.ofReal_lt_top⟩
  have le₂ : ω.map P ≤ dense q' := by
    refine Measure.le_iff.mpr fun A mA => ?_
    have mP : Measurable P := P.continuous.measurable
    rw [Measure.map_apply mP mA]
    simp only [ω]
    rw [dense, dense, withDensity_apply _ (mP mA), withDensity_apply _ mA]
    refine (lintegral_mono fun ζ => ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq ?_
    exact P.measurePreserving.setLIntegral_comp_preimage mA h'.meas.measurable.ennreal_ofReal
  obtain ⟨κ, fκ, uκ, m₁, m₂⟩ := exists_couple (dense q) (dense q') ω (a := id) (b := P) measurable_id P.continuous.measurable (by rw [Measure.map_id]; exact le₁) le₂
  let j (ζ : E) : E × E := (ζ, P ζ)
  have cj : Continuous j := continuous_id.prodMk P.continuous
  set π := ω.map (fun x => (id x, P x))+κ with hπ
  have pπ : IsProbabilityMeasure π := ⟨by
    have := congrArg (fun μ : Measure E => μ univ) m₁
    beta_reduce at this
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at this
    exact this.trans p₁.measure_univ⟩
  have sup : ∀ᵐ x ∂π, ‖x.1‖ ≤ R ∧ ‖x.2‖ ≤ R := by
    have s₁ := h.supp
    have s₂ := h'.supp
    rw [← m₁] at s₁
    rw [← m₂] at s₂
    exact (ae_of_ae_map measurable_fst.aemeasurable s₁).and (ae_of_ae_map measurable_snd.aemeasurable s₂)
  refine ⟨π, pπ, m₁, m₂, sup, fun F M cF hF => ?_⟩
  have iF : Integrable F π := Integrable.of_bound cF.aestronglyMeasurable M (sup.mono fun x hx => hF x hx.1 hx.2)
  have sκ : ∀ᵐ x ∂κ, ‖F x‖ ≤ M := (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl) : κ ≪ π) (sup.mono fun x hx => hF x hx.1 hx.2)
  have e₁ : ∫ x, F x ∂(ω.map j) = ∫ ζ, lapQ q q' P ζ*F (ζ, P ζ) := by
    rw [integral_map cj.measurable.aemeasurable cF.aestronglyMeasurable]
    exact dense_int cl.measurable l0 _
  have i := iF
  rw [hπ, integrable_add_measure] at i
  have e₂ : ∫ x, F x ∂π = ∫ x, F x ∂(ω.map j)+∫ x, F x ∂κ := integral_add_measure i.1 i.2
  rw [e₂, e₁, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const sκ).trans_eq ?_
  congr 1
  rw [measureReal_def, uκ, uω, ENNReal.toReal_sub_of_le _ ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_ofReal (integral_nonneg l0)]
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← h.one]
  exact integral_mono (lapQ_int h h' P) h.int fun ζ => min_le_left _ _
end HarmonicMaps
