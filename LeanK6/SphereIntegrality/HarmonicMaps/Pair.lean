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

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Couplings with a prescribed part

Two probability measures which dominate the images of a finite measure have a
coupling which contains the common image. -/
noncomputable section
namespace HarmonicMaps
open MeasureTheory Set

theorem inv_smul_mass {θ : Type*} [MeasurableSpace θ] (η : Measure θ) {t : ENNReal} (tt : t ≠ ⊤) (h : η univ = t) :
    t⁻¹ • t • η = η := by
  by_cases t0 : t = 0
  · have : η = 0 := Measure.measure_univ_eq_zero.mp (h.trans t0)
    rw [this, smul_zero, smul_zero]
  · rw [smul_smul, ENNReal.inv_mul_cancel t0 tt, one_smul]

theorem exists_couple {Ω₁ Ω₂ Ω : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω]
    (ν : Measure Ω₁) (ν' : Measure Ω₂) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] (ω : Measure Ω)
    {a : Ω → Ω₁} {b : Ω → Ω₂} (ma : Measurable a) (mb : Measurable b) (ha : ω.map a ≤ ν) (hb : ω.map b ≤ ν') :
    ∃ κ : Measure (Ω₁ × Ω₂), IsFiniteMeasure κ ∧ κ univ = 1-ω univ ∧
      (ω.map (fun x => (a x, b x))+κ).map Prod.fst = ν ∧ (ω.map (fun x => (a x, b x))+κ).map Prod.snd = ν' := by
  have wa : (ω.map a) univ = ω univ := by rw [Measure.map_apply ma MeasurableSet.univ, preimage_univ]
  have wb : (ω.map b) univ = ω univ := by rw [Measure.map_apply mb MeasurableSet.univ, preimage_univ]
  have w1 : ω univ ≤ 1 := by rw [← wa]; exact (ha univ).trans_eq measure_univ
  have : IsFiniteMeasure ω := ⟨w1.trans_lt ENNReal.one_lt_top⟩
  let ρ := ν-ω.map a
  let ρ' := ν'-ω.map b
  let t := 1-ω univ
  have tt : t ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
  have eρ : ρ+ω.map a = ν := Measure.sub_add_cancel_of_le ha
  have eρ' : ρ'+ω.map b = ν' := Measure.sub_add_cancel_of_le hb
  have mρ : ρ univ = t := by
    simp only [ρ, t]
    rw [Measure.sub_apply MeasurableSet.univ ha, wa, measure_univ]
  have mρ' : ρ' univ = t := by
    simp only [ρ', t]
    rw [Measure.sub_apply MeasurableSet.univ hb, wb, measure_univ]
  have fρ : IsFiniteMeasure ρ := ⟨by rw [mρ]; exact tt.lt_top⟩
  have fρ' : IsFiniteMeasure ρ' := ⟨by rw [mρ']; exact tt.lt_top⟩
  have pm : Measurable fun x => (a x, b x) := ma.prodMk mb
  have m₁ : (t⁻¹ • ρ.prod ρ').map Prod.fst = ρ := by
    rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, mρ', inv_smul_mass ρ tt mρ]
  have m₂ : (t⁻¹ • ρ.prod ρ').map Prod.snd = ρ' := by
    rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, mρ, inv_smul_mass ρ' tt mρ']
  have mκ : (t⁻¹ • ρ.prod ρ') univ = t := by
    have h := congrArg (fun η : Measure Ω₁ => η univ) m₁
    simp only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
    exact h.trans mρ
  refine ⟨t⁻¹ • ρ.prod ρ', ⟨by rw [mκ]; exact tt.lt_top⟩, mκ, ?_, ?_⟩
  · rw [Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst pm, m₁, add_comm]
    exact eρ
  · rw [Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd pm, m₂, add_comm]
    exact eρ'
end HarmonicMaps
