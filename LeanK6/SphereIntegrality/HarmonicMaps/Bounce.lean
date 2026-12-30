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

public import LeanK6.SphereIntegrality.HarmonicMaps.Mirror

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The Lipschitz estimate for random steps by comparison with a concave function of distance
-/
noncomputable section
namespace HarmonicMaps
open MeasureTheory Set Metric RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

set_option maxHeartbeats 1200000 in
/-- The Lipschitz estimate. -/
theorem reflect_bound {R C₀ C c : ℝ} (R1 : 1 ≤ R) (C₀0 : 0 ≤ C₀) (C0 : 0 ≤ C) (c0 : 0 < c) :
    ∃ K r h₁ : ℝ, 0 ≤ K ∧ 0 < r ∧ 0 < h₁ ∧ ∀ (h : ℝ) (z₀ : E) (σ : E → E →L[ℝ] E) (ν : E → Measure E) (D : E → E → ℝ) (M : ℝ),
      0 < h → h ≤ h₁ → 1 ≤ M → Steps h R C c ν σ (closedBall z₀ 1) → (∀ x ∈ closedBall z₀ 1, ‖σ x‖ ≤ 2) →
      (∀ x ∈ closedBall z₀ 1, ∃ τ : E →L[ℝ] E, ‖τ‖ ≤ 2 ∧ ∀ y, σ x (τ y) = y) →
      (∀ x ∈ closedBall z₀ 1, ∀ x' ∈ closedBall z₀ 1, ‖σ x-σ x'‖ ≤ C₀*‖x-x'‖) →
      (Continuous fun z : E × E => D z.1 z.2) → (∀ x x', 0 ≤ D x x') → (∀ x x', D x x' ≤ M) → (∀ x, D x x = 0) →
      (∀ x ∈ closedBall z₀ (1/2), ∀ x' ∈ closedBall z₀ (1/2), ∀ π : Measure (E × E), IsProbabilityMeasure π →
        π.map Prod.fst = ν x → π.map Prod.snd = ν x' →
          D x x' ≤ ∫ ζ, D (x+h • σ x ζ.1) (x'+h • σ x' ζ.2) ∂π+h^3) →
      ∀ x, ‖x-z₀‖ ≤ r → D z₀ x ≤ K*M*(‖x-z₀‖+h) := by
  let L := 4+C₀*R
  let C₃ := C*L+(C₀*R)^2+4*R*C
  let Q := 2*C*L+8*R*C+(C₀*R)^2+1
  let β := 4*(C₃+1)/c
  have L0 : 0 < L := by positivity
  have C₃0 : 0 ≤ C₃ := by positivity
  have Q0 : 0 < Q := by positivity
  have β0 : 0 < β := by positivity
  let r := min (1/2) (min (c/(8*Q)) (1/(2*β)))
  have r0 : 0 < r := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have r₁ : r ≤ 1/2 := min_le_left _ _
  have r₂ : 8*Q*r ≤ c := by
    have : r ≤ c/(8*Q) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have r₃ : 2*β*r ≤ 1 := by
    have : r ≤ 1/(2*β) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  let C₂ := 2*C+4*R^2
  let A' := 4*C₂/r^2+2
  let κ := (64*β+4*R+2)/c
  have A'0 : 0 < A' := by positivity
  have κ0 : 0 < κ := by positivity
  refine ⟨A'*κ+A'+2/r, r, min 1 (r/(8*R)), by positivity, r0, lt_min one_pos (by positivity), ?_⟩
  intro h z₀ σ ν D M h0 hh M1 st nσ inv lip cD D0 MetricPresentation diag cp
  have h1 : h ≤ 1 := hh.trans (min_le_left _ _)
  have h₂ : 8*R*h ≤ r := by
    have := hh.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have M0 : 0 < M := by linarith
  let A := M*A'
  let k := 2*M/r^2
  have A0 : 0 < A := by positivity
  have k0 : 0 < k := by positivity
  let Φ (z : E × E) : ℝ := A*(κ*h+(‖z.1-z.2‖-β*‖z.1-z.2‖^2))+k*(‖z.1-z₀‖^2+‖z.2-z₀‖^2)
  have cΦ : Continuous Φ := by simp only [Φ]; fun_prop
  have K0 : (closedBall z₀ r ×ˢ closedBall z₀ r).Nonempty := ⟨(z₀, z₀), mem_closedBall_self r0.le, mem_closedBall_self r0.le⟩
  obtain ⟨⟨x, x'⟩, hz, top⟩ := ((isCompact_closedBall z₀ r).prod (isCompact_closedBall z₀ r)).exists_isMaxOn K0
    (cD.sub cΦ).continuousOn
  have hx : ‖x-z₀‖ ≤ r := mem_closedBall_iff_norm.mp hz.1
  have hx' : ‖x'-z₀‖ ≤ r := mem_closedBall_iff_norm.mp hz.2
  let S := D x x'-Φ (x, x')
  have top (y y' : E) (hy : ‖y-z₀‖ ≤ r) (hy' : ‖y'-z₀‖ ≤ r) : D y y'-Φ (y, y') ≤ S :=
    top (a := (y, y')) ⟨mem_closedBall_iff_norm.mpr hy, mem_closedBall_iff_norm.mpr hy'⟩
  have φ0 (y y' : E) (hy : ‖y-z₀‖ ≤ r) (hy' : ‖y'-z₀‖ ≤ r) : 0 ≤ ‖y-y'‖-β*‖y-y'‖^2 := by
    have : ‖y-y'‖ ≤ 2*r := by
      rw [← sub_sub_sub_cancel_right y y' z₀]
      linarith [norm_sub_le (y-z₀) (y'-z₀)]
    have : β*‖y-y'‖ ≤ 1 := by nlinarith
    nlinarith [norm_nonneg (y-y')]
  have S0 : S ≤ 0 := by
    by_contra S0
    rw [not_le] at S0
    have ne : x ≠ x' := by
      rintro rfl
      have : 0 ≤ Φ (x, x) := by
        have : Φ (x, x) = A*(κ*h)+k*(‖x-z₀‖^2+‖x-z₀‖^2) := by simp only [Φ, sub_self, norm_zero]; ring
        rw [this]; positivity
      simp only [S, diag] at S0
      linarith
    have edge (y y' : E) (hy : ‖y-z₀‖ ≤ r) (hy' : ‖y'-z₀‖ ≤ r) (hS : 0 < D y y'-Φ (y, y')) :
        ‖y-z₀‖ ≤ r-2*R*h ∧ ‖y'-z₀‖ ≤ r-2*R*h := by
      have big (t : ℝ) (ht : r-2*R*h < t) : M ≤ k*t^2 := by
        have : 3/4*r ≤ t := by linarith
        have : (3/4*r)^2 ≤ t^2 := by gcongr
        have : k*(3/4*r)^2 ≤ k*t^2 := by gcongr
        have e : k*(3/4*r)^2 = M*(9/8) := by simp only [k]; field_simp; norm_num
        rw [e] at this
        linarith
      have p := φ0 y y' hy hy'
      have p' : 0 ≤ A*(κ*h+(‖y-y'‖-β*‖y-y'‖^2)) := mul_nonneg A0.le (add_nonneg (by positivity) p)
      have dm := MetricPresentation y y'
      simp only [Φ] at hS
      constructor <;> by_contra no <;> rw [not_le] at no <;> have b := big _ no
      · have : 0 ≤ k*‖y'-z₀‖^2 := by positivity
        linarith
      · have : 0 ≤ k*‖y-z₀‖^2 := by positivity
        linarith
    obtain ⟨ix, ix'⟩ := edge x x' hx hx' S0
    have big : ∀ y, ‖y-z₀‖ ≤ r → y ∈ closedBall z₀ 1 := fun y hy => mem_closedBall_iff_norm.mpr (by linarith)
    have vx := big x hx
    have vx' := big x' hx'
    have pr := st.prob x vx
    have pr' := st.prob x' vx'
    set ρ := ‖x-x'‖ with hρ
    have ρ0 : 0 < ρ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    have ρr : ρ ≤ 2*r := by
      rw [hρ, ← sub_sub_sub_cancel_right x x' z₀]
      linarith [norm_sub_le (x-z₀) (x'-z₀)]
    let Z (ζ : E × E) : E := x+h • σ x ζ.1-(x'+h • σ x' ζ.2)
    have cZ : Continuous Z := by simp only [Z]; fun_prop
    have stay (y : E) (hy : ‖y-z₀‖ ≤ r-2*R*h) (vy : y ∈ closedBall z₀ 1) (ζ : E) (hζ : ‖ζ‖ ≤ R) : ‖y+h • σ y ζ-z₀‖ ≤ r := by
      have : ‖h • σ y ζ‖ ≤ h*(2*R) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
        gcongr
        exact ((σ y).le_opNorm _).trans (by gcongr; exact nσ y vy)
      rw [add_sub_right_comm]
      linarith [norm_add_le (y-z₀) (h • σ y ζ)]
    have main (π : Measure (E × E)) (pπ : IsProbabilityMeasure π) (m₁ : π.map Prod.fst = ν x) (m₂ : π.map Prod.snd = ν x') :
        A*(ρ-β*ρ^2) ≤ A*(∫ ζ, ‖Z ζ‖ ∂π-β*∫ ζ, ‖Z ζ‖^2 ∂π)-A*κ*h*π.real {ζ | Z ζ = 0}+(A-2*M)*h^2+h^3 := by
      have hπ : ∀ᵐ ζ ∂π, ‖ζ.1‖ ≤ R ∧ ‖ζ.2‖ ≤ R := by
        have a₁ := ae_of_ae_map measurable_fst.aemeasurable (by rw [m₁]; exact st.supp x vx)
        have a₂ := ae_of_ae_map measurable_snd.aemeasurable (by rw [m₂]; exact st.supp x' vx')
        exact a₁.and a₂
      have mZ : MeasurableSet {ζ | Z ζ = 0} := (isClosed_singleton.preimage cZ).measurableSet
      let I : E × E → ℝ := {ζ | Z ζ = 0}.indicator fun _ => A*κ*h
      have iI : Integrable I π := (integrable_const _).indicator mZ
      let q₁ (ζ : E × E) : ℝ := ‖x-z₀+h • σ x ζ.1‖^2
      let q₂ (ζ : E × E) : ℝ := ‖x'-z₀+h • σ x' ζ.2‖^2
      have c₁ : Continuous q₁ := by simp only [q₁]; fun_prop
      have c₂ : Continuous q₂ := by simp only [q₂]; fun_prop
      have b₁ : ∫ ζ, q₁ ζ ∂π ≤ ‖x-z₀‖^2+C₂*h^2 := by
        have : ∫ ζ, q₁ ζ ∂π = ∫ ζ, ‖x-z₀+h • σ x ζ‖^2 ∂ν x := by
          rw [← m₁, integral_map measurable_fst.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
        rw [this]
        exact second (st.supp x vx) h0 (by linarith) C0 (st.mean x vx) (hx.trans r₁) (nσ x vx)
      have b₂ : ∫ ζ, q₂ ζ ∂π ≤ ‖x'-z₀‖^2+C₂*h^2 := by
        have : ∫ ζ, q₂ ζ ∂π = ∫ ζ, ‖x'-z₀+h • σ x' ζ‖^2 ∂ν x' := by
          rw [← m₂, integral_map measurable_snd.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
        rw [this]
        exact second (st.supp x' vx') h0 (by linarith) C0 (st.mean x' vx') (hx'.trans r₁) (nσ x' vx')
      have half {y : E} (hy : ‖y-z₀‖ ≤ r) : y ∈ closedBall z₀ (1/2) := mem_closedBall_iff_norm.mpr (hy.trans r₁)
      have s := cp x (half hx) x' (half hx') π pπ m₁ m₂
      have cZ2 : Continuous fun ζ => ‖Z ζ‖^2 := cZ.norm.pow 2
      have le : ∫ ζ, D (x+h • σ x ζ.1) (x'+h • σ x' ζ.2) ∂π ≤
          ∫ ζ, (((A*κ*h+S)+(A*‖Z ζ‖-A*β*‖Z ζ‖^2))+(k*q₁ ζ+k*q₂ ζ)-I ζ) ∂π := by
        refine integral_mono_ae (int_bdd hπ (cD.comp (by fun_prop : Continuous fun ζ : E × E => (x+h • σ x ζ.1, x'+h • σ x' ζ.2))))
          ((int_bdd hπ (by fun_prop)).sub iI) ?_
        filter_upwards [hπ] with ζ hζ
        have s₁ := stay x ix vx ζ.1 hζ.1
        have s₂ := stay x' ix' vx' ζ.2 hζ.2
        have e₁ : x+h • σ x ζ.1-z₀ = x-z₀+h • σ x ζ.1 := by abel
        have e₂ : x'+h • σ x' ζ.2-z₀ = x'-z₀+h • σ x' ζ.2 := by abel
        by_cases zz : Z ζ = 0
        · have : I ζ = A*κ*h := indicator_of_mem (s := {ζ | Z ζ = 0}) zz _
          rw [this, sub_eq_zero.mp zz, diag, zz, norm_zero]
          have : 0 ≤ k*q₁ ζ := by positivity
          have : 0 ≤ k*q₂ ζ := by positivity
          linarith
        · have : I ζ = 0 := indicator_of_notMem (s := {ζ | Z ζ = 0}) zz _
          rw [this]
          have t := top _ _ s₁ s₂
          simp only [Φ, e₁, e₂] at t
          change D _ _-(A*(κ*h+(‖Z ζ‖-β*‖Z ζ‖^2))+k*(q₁ ζ+q₂ ζ)) ≤ S at t
          linarith
      have i₁ : Integrable (fun ζ => A*‖Z ζ‖) π := int_bdd hπ (by fun_prop)
      have i₂ : Integrable (fun ζ => A*β*‖Z ζ‖^2) π := int_bdd hπ (by fun_prop)
      have i₃ : Integrable (fun ζ => k*q₁ ζ) π := int_bdd hπ (by fun_prop)
      have i₄ : Integrable (fun ζ => k*q₂ ζ) π := int_bdd hπ (by fun_prop)
      have i₅ : Integrable (fun ζ => A*‖Z ζ‖-A*β*‖Z ζ‖^2) π := i₁.sub i₂
      have i₆ : Integrable (fun ζ => k*q₁ ζ+k*q₂ ζ) π := i₃.add i₄
      have i₇ : Integrable (fun ζ => A*κ*h+S+(A*‖Z ζ‖-A*β*‖Z ζ‖^2)) π := (integrable_const _).add i₅
      have i₈ : Integrable (fun ζ => A*κ*h+S+(A*‖Z ζ‖-A*β*‖Z ζ‖^2)+(k*q₁ ζ+k*q₂ ζ)) π := i₇.add i₆
      rw [integral_sub i₈ iI, integral_add i₇ i₆, integral_add (integrable_const _) i₅, integral_sub i₁ i₂,
        integral_add i₃ i₄, integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul] at le
      have eI : ∫ ζ, I ζ ∂π = A*κ*h*π.real {ζ | Z ζ = 0} := by
        rw [integral_indicator_const _ mZ, smul_eq_mul, mul_comm]
      rw [eI] at le
      have k₁ : k*∫ ζ, q₁ ζ ∂π ≤ k*(‖x-z₀‖^2+C₂*h^2) := by gcongr
      have k₂ : k*∫ ζ, q₂ ζ ∂π ≤ k*(‖x'-z₀‖^2+C₂*h^2) := by gcongr
      have k₃ : 2*(k*C₂) = A-2*M := by simp only [k, A, A']; field_simp; ring
      have eS : D x x' = A*(κ*h+(ρ-β*ρ^2))+k*(‖x-z₀‖^2+‖x'-z₀‖^2)+S := by simp only [S, Φ]; ring
      rw [eS] at s
      have : 2*(k*C₂)*h^2 = (A-2*M)*h^2 := by rw [k₃]
      linarith
    have pair {ω : Measure E} {a b : E → E} (ma : Measurable a) (mb : Measurable b) (ha : ω.map a ≤ ν x) (hb : ω.map b ≤ ν x') :
        IsFiniteMeasure ω ∧ ∃ κ' : Measure (E × E), IsFiniteMeasure κ' ∧ κ'.real univ = 1-ω.real univ ∧
          IsProbabilityMeasure (ω.map (fun ζ => (a ζ, b ζ))+κ') ∧
          (∀ᵐ ζ ∂(ω.map (fun ζ => (a ζ, b ζ))+κ'), ‖ζ.1‖ ≤ R ∧ ‖ζ.2‖ ≤ R) ∧
          A*(ρ-β*ρ^2) ≤ A*(∫ ζ, ‖Z ζ‖ ∂(ω.map (fun ζ => (a ζ, b ζ))+κ')-β*∫ ζ, ‖Z ζ‖^2 ∂(ω.map (fun ζ => (a ζ, b ζ))+κ'))-
            A*κ*h*(ω.map (fun ζ => (a ζ, b ζ))+κ').real {ζ | Z ζ = 0}+(A-2*M)*h^2+h^3 := by
      have w1 : ω univ ≤ 1 := by
        have : (ω.map a) univ = ω univ := by rw [Measure.map_apply ma MeasurableSet.univ, preimage_univ]
        rw [← this]; exact (ha univ).trans_eq measure_univ
      obtain ⟨κ', fκ, mκ, m₁, m₂⟩ := exists_couple (ν x) (ν x') ω ma mb ha hb
      have pπ : IsProbabilityMeasure (ω.map (fun ζ => (a ζ, b ζ))+κ') := ⟨by
        have h := congrArg (fun η : Measure E => η univ) m₁
        simp only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
        exact h.trans measure_univ⟩
      refine ⟨⟨w1.trans_lt ENNReal.one_lt_top⟩, κ', fκ, ?_, pπ, ?_, main _ pπ m₁ m₂⟩
      · rw [measureReal_def, mκ, ENNReal.toReal_sub_of_le w1 ENNReal.one_ne_top, ENNReal.toReal_one]; rfl
      · have a₁ := ae_of_ae_map measurable_fst.aemeasurable (by rw [m₁]; exact st.supp x vx)
        have a₂ := ae_of_ae_map measurable_snd.aemeasurable (by rw [m₂]; exact st.supp x' vx')
        exact a₁.and a₂
    have h2 : 0 < h^2 := by positivity
    have h3 : h^3 ≤ h^2 := by
      have : h^3 = h^2*h := by ring
      rw [this]; exact mul_le_of_le_one_right h2.le h1
    have Mh : h^2 ≤ M*h^2 := le_mul_of_one_le_left h2.le M1
    rcases le_or_gt (8*h) ρ with fa | ne'
    · obtain ⟨τ, nτ, hτ⟩ := inv x vx
      have τ0 : 0 < ‖τ (x-x')‖ := by
        refine norm_pos_iff.mpr fun z => sub_ne_zero.mpr ne ?_
        rw [← hτ (x-x'), z, map_zero]
      have n1 : ‖‖τ (x-x')‖⁻¹ • τ (x-x')‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ τ0.ne']
      obtain ⟨ω, le₁, le₂, low, bg, od⟩ := st.turned x vx x' vx' _ n1
      obtain ⟨fω, κ', fκ, mκ, pπ, hπ, m⟩ := pair (a := fun ζ => ζ) measurable_id (turn_meas _)
        (by rw [Measure.map_id']; exact le₁) le₂
      have sω : ∀ᵐ ζ ∂ω, ‖ζ‖ ≤ R := ae_mono le₁ (st.supp x vx)
      have sκ : ∀ᵐ ζ ∂κ', ‖ζ.1‖ ≤ R ∧ ‖ζ.2‖ ≤ R := ae_mono (Measure.le_add_left le_rfl) hπ
      obtain ⟨f₁, f₂⟩ := far h0 R1 C0 C₀0 fa (by linarith) (nσ x vx) nτ hτ (lip x vx x' vx') (nσ x' vx') sω sκ mκ low bg od
      set π₀ := ω.map (fun ζ => (ζ, turn (‖τ (x-x')‖⁻¹ • τ (x-x')) ζ))+κ'
      have f₁ : ∫ ζ, ‖Z ζ‖ ∂π₀ ≤ ρ+C₃*h^2 := f₁
      have f₂ : ρ^2+(c/2-(Q-1)*ρ)*h^2 ≤ ∫ ζ, ‖Z ζ‖^2 ∂π₀ := by
        refine Eq.trans_le ?_ f₂
        simp only [Q, L]; ring
      have g₂ : ρ^2+c/4*h^2 ≤ ∫ ζ, ‖Z ζ‖^2 ∂π₀ := by
        refine le_trans ?_ f₂
        have : (Q-1)*ρ ≤ c/4 := by nlinarith
        have : c/4*h^2 ≤ (c/2-(Q-1)*ρ)*h^2 := by gcongr; linarith
        linarith
      have g₃ : β*(ρ^2+c/4*h^2) ≤ β*∫ ζ, ‖Z ζ‖^2 ∂π₀ := by gcongr
      have g₄ : β*(ρ^2+c/4*h^2) = β*ρ^2+(C₃+1)*h^2 := by simp only [β]; field_simp
      have g₅ := mul_le_mul_of_nonneg_left (sub_le_sub f₁ (g₄.symm.trans_le g₃)) A0.le
      have g₆ : 0 ≤ A*κ*h*π₀.real {ζ | Z ζ = 0} := by positivity
      linarith
    · obtain ⟨ω, a, b, ma, mb, le₁, le₂, low, eq⟩ := st.meet x vx x' vx' ne'.le
      obtain ⟨fω, κ', fκ, mκ, pπ, hπ, m⟩ := pair ma mb le₁ le₂
      have mab : Measurable fun ζ => (a ζ, b ζ) := ma.prodMk mb
      have g₁ : c ≤ (ω.map (fun ζ => (a ζ, b ζ))+κ').real {ζ | Z ζ = 0} := by
        refine low.trans ?_
        have mZ : MeasurableSet {ζ | Z ζ = 0} := (isClosed_singleton.preimage cZ).measurableSet
        have e : ω univ = (ω.map fun ζ => (a ζ, b ζ)) {ζ | Z ζ = 0} := by
          rw [Measure.map_apply mab mZ]
          congr 1
          exact (eq_univ_of_forall fun ζ => sub_eq_zero.mpr (eq ζ)).symm
        rw [measureReal_def, measureReal_def, e]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_add_right le_rfl _)
      have g₂ : ∫ ζ, ‖Z ζ‖ ∂(ω.map (fun ζ => (a ζ, b ζ))+κ') ≤ ρ+4*R*h := by
        refine (integral_mono_ae (int_bdd hπ cZ.norm) (integrable_const (ρ+4*R*h)) ?_).trans_eq (by simp)
        filter_upwards [hπ] with ζ hζ
        have a₁ : ‖σ x ζ.1‖ ≤ 2*R := ((σ x).le_opNorm _).trans (mul_le_mul (nσ x vx) hζ.1 (norm_nonneg _) (by norm_num))
        have a₂ : ‖σ x' ζ.2‖ ≤ 2*R := ((σ x').le_opNorm _).trans (mul_le_mul (nσ x' vx') hζ.2 (norm_nonneg _) (by norm_num))
        have e : Z ζ = (x-x')+h • (σ x ζ.1-σ x' ζ.2) := by simp only [Z]; module
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
        have := norm_sub_le (σ x ζ.1) (σ x' ζ.2)
        nlinarith
      have g₃ : 0 ≤ ∫ ζ, ‖Z ζ‖^2 ∂(ω.map (fun ζ => (a ζ, b ζ))+κ') := integral_nonneg fun _ => sq_nonneg _
      have g₄ : β*ρ^2 ≤ β*(64*h) := by
        gcongr
        have : ρ^2 ≤ (8*h)^2 := by gcongr
        nlinarith
      have g₅ : A*κ*h*c ≤ A*κ*h*(ω.map (fun ζ => (a ζ, b ζ))+κ').real {ζ | Z ζ = 0} := by gcongr
      have g₆ : A*κ*h*c = A*((64*β+4*R+2)*h) := by simp only [κ]; field_simp
      have g₇ : A*(∫ ζ, ‖Z ζ‖ ∂(ω.map (fun ζ => (a ζ, b ζ))+κ')-β*∫ ζ, ‖Z ζ‖^2 ∂(ω.map (fun ζ => (a ζ, b ζ))+κ')) ≤ A*(ρ+4*R*h) := by
        gcongr
        have : 0 ≤ β*∫ ζ, ‖Z ζ‖^2 ∂(ω.map (fun ζ => (a ζ, b ζ))+κ') := by positivity
        linarith
      have g₈ : A*(β*ρ^2) ≤ A*(β*(64*h)) := by gcongr
      have g₉ : A*h^2 ≤ A*h := by gcongr; nlinarith
      have : 0 < A*h := by positivity
      linarith
  have t := fun y hy => (top z₀ y (by rw [sub_self, norm_zero]; exact r0.le) hy).trans S0
  intro y hy
  have t := t y hy
  simp only [Φ, sub_self, norm_zero] at t
  rw [norm_sub_rev z₀ y] at t
  have e₁ : k*‖y-z₀‖^2 ≤ 2/r*M*‖y-z₀‖ := by
    have : k*‖y-z₀‖^2 ≤ k*(r*‖y-z₀‖) := by gcongr; nlinarith [norm_nonneg (y-z₀)]
    have e : k*(r*‖y-z₀‖) = 2/r*M*‖y-z₀‖ := by simp only [k]; field_simp
    linarith
  have e₂ : 0 ≤ A*(β*‖y-z₀‖^2) := by positivity
  have e₃ : 0 ≤ A'*κ*M*‖y-z₀‖ := by positivity
  have e₄ : 0 ≤ (A'+2/r)*M*h := by positivity
  simp only [A] at t e₂
  nlinarith
end HarmonicMaps
