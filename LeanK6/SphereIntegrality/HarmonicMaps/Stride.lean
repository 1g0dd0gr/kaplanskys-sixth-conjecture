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
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Steps with a density close to a radial one

The conditions of the Lipschitz estimate for steps with densities at distance
`O(h)` from a radial density which is positive on a large ball. -/
noncomputable section
namespace HarmonicMaps
open MeasureTheory Set Metric RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The measure with a density. -/
def dense (p : E → ℝ) : Measure E := volume.withDensity fun ζ => ENNReal.ofReal (p ζ)

theorem dense_int {p : E → ℝ} (mp : Measurable p) (p0 : ∀ ζ, 0 ≤ p ζ) (f : E → ℝ) : ∫ ζ, f ζ ∂dense p = ∫ ζ, p ζ*f ζ := by
  rw [dense, integral_withDensity_eq_integral_toReal_smul mp.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  simp only [ENNReal.toReal_ofReal (p0 ζ), smul_eq_mul]

theorem int_of_supp {p : E → ℝ} (mp : Measurable p) {R K : ℝ} (hK : ∀ ζ, ‖ζ‖ ≤ R → |p ζ| ≤ K) (off : ∀ ζ, R < ‖ζ‖ → p ζ = 0) :
    Integrable p := by
  refine Measure.integrableOn_of_bounded (s := closedBall (0 : E) R) (M := K) measure_closedBall_lt_top.ne
    mp.aestronglyMeasurable ?_ |>.integrable_of_forall_notMem_eq_zero fun ζ hζ => off ζ (by simpa using hζ)
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with ζ hζ using hK ζ (mem_closedBall_zero_iff.mp hζ)

theorem dense_univ {p : E → ℝ} (ip : Integrable p) (p0 : ∀ ζ, 0 ≤ p ζ) : (dense p) univ = ENNReal.ofReal (∫ ζ, p ζ) := by
  rw [dense, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ofReal_integral_eq_lintegral_ofReal ip (.of_forall p0)]

/-- The turn preserves the volume. -/
theorem turn_pres {e : E} (he : ‖e‖ = 1) : MeasurePreserving (turn e) (volume : Measure E) volume := by
  let r : E ≃ₗᵢ[ℝ] E := (ℝ ∙ e)ᗮ.reflection
  have hr (ζ : E) : r ζ = ζ-(2*⟪e, ζ⟫) • e := by
    simp only [r, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, he]
    simp; module
  refine ⟨turn_meas e, Measure.ext fun A mA => ?_⟩
  have mB : MeasurableSet (closedBall (0 : E) 1) := measurableSet_closedBall
  have m₁ : MeasurableSet (turn e ⁻¹' A) := turn_meas e mA
  rw [Measure.map_apply (turn_meas e) mA, ← measure_inter_add_sdiff (turn e ⁻¹' A) mB, ← measure_inter_add_sdiff A mB]
  congr 1
  · have : turn e ⁻¹' A ∩ closedBall 0 1 = r ⁻¹' (A ∩ closedBall 0 1) := by
      ext ζ
      simp only [mem_inter_iff, mem_preimage, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      refine and_congr_left fun h => ?_
      rw [turn, ite_eq_left h, hr]
    rw [this, r.measurePreserving.measure_preimage (mA.inter mB).nullMeasurableSet]
  · congr 1
    ext ζ
    simp only [mem_sdiff, mem_preimage, mem_closedBall_zero_iff]
    refine and_congr_left fun h => ?_
    rw [turn, ite_eq_right h]

/-- The image of a uniform measure under an affine map. -/
theorem image_le {K : ENNReal} (hK : volume (closedBall (0 : E) 2) ≤ K*volume (closedBall (0 : E) 1))
    {τ σ : E →L[ℝ] E} (nτ : ‖τ‖ ≤ 2) (nσ : ‖σ‖ ≤ 2) (στ : ∀ y, σ (τ y) = y) {u : E} (hu : ‖u‖ ≤ 8) {κ : ENNReal} {ν : Measure E}
    (hν : ∀ A, MeasurableSet A → κ*K*volume (A ∩ closedBall 0 18) ≤ ν A) :
    (κ • volume.restrict (closedBall (0 : E) 1)).map (fun s => τ (s+u)) ≤ ν := by
  have m : Measurable fun s => τ (s+u) := Continuous.measurable (by fun_prop)
  have det : ENNReal.ofReal |LinearMap.det (σ : E →ₗ[ℝ] E)| ≤ K := by
    have h := Measure.addHaar_image_linearMap (volume : Measure E) (σ : E →ₗ[ℝ] E) (closedBall 0 1)
    have sub : (σ : E →ₗ[ℝ] E) '' closedBall 0 1 ⊆ closedBall 0 2 := by
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_closedBall_zero_iff] at hy ⊢
      calc ‖σ y‖ ≤ ‖σ‖*‖y‖ := σ.le_opNorm y
        _ ≤ 2*1 := by gcongr
        _ = 2 := by norm_num
    have h' := h.symm.trans_le ((measure_mono sub).trans hK)
    exact (ENNReal.mul_le_mul_iff_left (measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne).mp h'
  refine Measure.le_iff.mpr fun A mA => ?_
  rw [Measure.map_apply m mA, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply (m mA)]
  refine le_trans ?_ (hν A mA)
  rw [mul_assoc]
  gcongr
  have sub : (fun s => τ (s+u)) ⁻¹' A ∩ closedBall 0 1 ⊆ (· + u) ⁻¹' ((σ : E →ₗ[ℝ] E) '' (A ∩ closedBall 0 18)) := by
    rintro s ⟨hs, h1⟩
    refine ⟨τ (s+u), ⟨hs, ?_⟩, στ _⟩
    rw [mem_closedBall_zero_iff] at h1 ⊢
    calc ‖τ (s+u)‖ ≤ ‖τ‖*‖s+u‖ := τ.le_opNorm _
      _ ≤ 2*(1+8) := by gcongr; exact (norm_add_le _ _).trans (add_le_add h1 hu)
      _ = 18 := by norm_num
  refine (measure_mono sub).trans ?_
  rw [measure_preimage_add_right, Measure.addHaar_image_linearMap]
  gcongr

/-- An odd function is nearly orthogonal to a density which is nearly radial. -/
theorem near_odd {R P δ L : ℝ} {p₀ m f : E → ℝ} (m₀ : Measurable p₀) (mm : Measurable m) (mf : Measurable f) (P0 : 0 ≤ P)
    (hP : ∀ ζ, |p₀ ζ| ≤ P) (rad : ∀ ζ, p₀ (-ζ) = p₀ ζ) (off₀ : ∀ ζ, R < ‖ζ‖ → p₀ ζ = 0) (off : ∀ ζ, R < ‖ζ‖ → m ζ = 0)
    (δ0 : 0 ≤ δ) (near : ∀ ζ, |m ζ-p₀ ζ| ≤ δ) (hf : ∀ ζ, ‖ζ‖ ≤ R → |f ζ| ≤ L) (odd : ∀ ζ, f (-ζ) = -f ζ) :
    |∫ ζ, m ζ*f ζ| ≤ δ*L*volume.real (closedBall (0 : E) R) := by
  have i₀ : Integrable fun ζ => p₀ ζ*f ζ := int_of_supp (m₀.mul mf) (R := R) (K := P*L) (fun ζ hζ => by
    rw [abs_mul]; exact mul_le_mul (hP ζ) (hf ζ hζ) (abs_nonneg _) P0) fun ζ hζ => by simp only [off₀ ζ hζ, zero_mul]
  have b (ζ : E) (hζ : ‖ζ‖ ≤ R) : |(m ζ-p₀ ζ)*f ζ| ≤ δ*L := by
    rw [abs_mul]; exact mul_le_mul (near ζ) (hf ζ hζ) (abs_nonneg _) δ0
  have i₁ : Integrable fun ζ => (m ζ-p₀ ζ)*f ζ := int_of_supp ((mm.sub m₀).mul mf) (R := R) (K := δ*L) b
    fun ζ hζ => by simp only [off ζ hζ, off₀ ζ hζ, sub_self, zero_mul]
  have z : ∫ ζ, p₀ ζ*f ζ = 0 := by
    have h := integral_neg_eq_self (fun ζ => p₀ ζ*f ζ) (volume : Measure E)
    simp only [rad, odd, mul_neg, integral_neg] at h
    linarith
  have e : ∫ ζ, m ζ*f ζ = ∫ ζ in closedBall 0 R, (m ζ-p₀ ζ)*f ζ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ => by
      have hζ : R < ‖ζ‖ := by simpa using hζ
      rw [off ζ hζ, off₀ ζ hζ, sub_self, zero_mul]]
    rw [← add_zero (∫ ζ, (m ζ-p₀ ζ)*f ζ), ← z, ← integral_add i₁ i₀]
    exact integral_congr_ae (.of_forall fun ζ => by ring)
  rw [e, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun ζ hζ => b ζ (mem_closedBall_zero_iff.mp hζ)

theorem dense_ge {p : E → ℝ} {c r : ℝ} (low : ∀ ζ, ‖ζ‖ ≤ r → c ≤ p ζ) {A : Set E} (mA : MeasurableSet A) :
    ENNReal.ofReal c*volume (A ∩ closedBall 0 r) ≤ dense p A := by
  have mB : MeasurableSet (A ∩ closedBall 0 r) := mA.inter measurableSet_closedBall
  rw [dense, withDensity_apply _ mA, ← setLIntegral_const]
  refine (setLIntegral_mono_ae' mB (.of_forall fun ζ hζ => ?_)).trans (lintegral_mono_set inter_subset_left)
  exact ENNReal.ofReal_le_ofReal (low ζ (mem_closedBall_zero_iff.mp hζ.2))

/-- Steps with densities close to a radial one. -/
theorem exists_steps {R c₂ C₁ : ℝ} (hR : 20 ≤ R) (c0 : 0 < c₂) (C₁0 : 0 ≤ C₁) {p₀ : E → ℝ} (cp : Continuous p₀)
    (rad : ∀ ζ ζ', ‖ζ‖ = ‖ζ'‖ → p₀ ζ = p₀ ζ') (low : ∀ ζ, ‖ζ‖ ≤ 20 → c₂ ≤ p₀ ζ) (off : ∀ ζ, R < ‖ζ‖ → p₀ ζ = 0)
    (one : ∫ ζ, p₀ ζ = 1) : ∃ C c h₂ : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < h₂ ∧ ∀ (h : ℝ) (p : E → E → ℝ) (σ : E → E →L[ℝ] E) (V : Set E),
      0 < h → h ≤ h₂ → (∀ x ∈ V, Measurable (p x) ∧ (∀ ζ, 0 ≤ p x ζ) ∧ (∀ ζ, R < ‖ζ‖ → p x ζ = 0) ∧ ∫ ζ, p x ζ = 1 ∧
        ∀ ζ, |p x ζ-p₀ ζ| ≤ C₁*h) → (∀ x ∈ V, ‖σ x‖ ≤ 2) → (∀ x ∈ V, ∃ τ : E →L[ℝ] E, ‖τ‖ ≤ 2 ∧ ∀ y, σ x (τ y) = y) →
      Steps h R C c (fun x => dense (p x)) σ V := by
  have R0 : 0 < R := by linarith
  let v := volume.real (closedBall (0 : E) R)
  have v0 : 0 ≤ v := measureReal_nonneg
  obtain ⟨P, hP'⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn cp.continuousOn
  have P0 : 0 ≤ P := (norm_nonneg _).trans (hP' 0 (mem_closedBall_self R0.le))
  have hP (ζ : E) : |p₀ ζ| ≤ P := by
    rcases le_or_gt ‖ζ‖ R with h | h
    · exact hP' ζ (mem_closedBall_zero_iff.mpr h)
    · rw [off ζ h, abs_zero]; exact P0
  let K : ENNReal := volume (closedBall (0 : E) 2)/volume (closedBall (0 : E) 1)
  have v₁ : volume (closedBall (0 : E) 1) ≠ 0 := (measure_closedBall_pos _ _ one_pos).ne'
  have v₁' : volume (closedBall (0 : E) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have eK : K*volume (closedBall (0 : E) 1) = volume (closedBall (0 : E) 2) := ENNReal.div_mul_cancel v₁ v₁'
  have K1 : K ≠ ⊤ := (ENNReal.div_lt_top measure_closedBall_lt_top.ne v₁).ne
  have K0 : K ≠ 0 := by
    intro z
    rw [z, zero_mul] at eK
    exact (measure_closedBall_pos (volume : Measure E) 0 two_pos).ne eK
  let κ : ENNReal := ENNReal.ofReal (c₂/2)/K
  have eκ : κ*K = ENNReal.ofReal (c₂/2) := ENNReal.div_mul_cancel K0 K1
  have κ1 : κ ≠ ⊤ := (ENNReal.div_lt_top ENNReal.ofReal_ne_top K0).ne
  have κ0 : κ ≠ 0 := by
    intro z
    rw [z, zero_mul] at eκ
    exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < c₂/2)).ne eκ
  let c₃ := (κ • volume.restrict (closedBall (0 : E) 1)).real univ
  have c₃0 : 0 < c₃ := by
    simp only [c₃, measureReal_def, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (mul_ne_zero κ0 v₁) (ENNReal.mul_ne_top κ1 v₁')
  let c₄ := c₂/32*volume.real (closedBall (0 : E) (1/4))
  have c₄0 : 0 < c₄ := by
    have : 0 < volume.real (closedBall (0 : E) (1/4)) :=
      ENNReal.toReal_pos (measure_closedBall_pos _ _ (by norm_num)).ne' measure_closedBall_lt_top.ne
    positivity
  refine ⟨C₁*v*R, min c₃ c₄, c₂/(2*(C₁+1)), by positivity, lt_min c₃0 c₄0, by positivity, ?_⟩
  intro h p σ V h0 hh hp nσ inv
  have h₂ : C₁*h ≤ c₂/2 := by
    rw [le_div_iff₀ (by positivity)] at hh
    nlinarith
  have δ0 : 0 ≤ C₁*h := by positivity
  have neg (ζ : E) : p₀ (-ζ) = p₀ ζ := rad _ _ (norm_neg ζ)
  have bd {q : E → ℝ} (near : ∀ ζ, |q ζ-p₀ ζ| ≤ C₁*h) (ζ : E) : |q ζ| ≤ P+C₁*h := by
    have := abs_add_le (q ζ-p₀ ζ) (p₀ ζ)
    rw [sub_add_cancel] at this
    linarith [near ζ, hP ζ]
  have large {q : E → ℝ} (near : ∀ ζ, |q ζ-p₀ ζ| ≤ C₁*h) (ζ : E) (hζ : ‖ζ‖ ≤ 20) : c₂/2 ≤ q ζ := by
    have := (abs_le.mp (near ζ)).1
    linarith [low ζ hζ]
  constructor
  · intro x hx
    obtain ⟨mp, p0, po, p1, near⟩ := hp x hx
    exact ⟨by rw [dense_univ (int_of_supp mp (fun ζ _ => bd near ζ) po) p0, p1, ENNReal.ofReal_one]⟩
  · intro x hx
    obtain ⟨mp, p0, po, p1, near⟩ := hp x hx
    rw [dense, ae_withDensity_iff mp.ennreal_ofReal]
    refine .of_forall fun ζ hζ => ?_
    by_contra no
    rw [not_le] at no
    simp only [po ζ no, ENNReal.ofReal_zero, ne_eq, not_true] at hζ
  · intro x hx l
    obtain ⟨mp, p0, po, p1, near⟩ := hp x hx
    rw [dense_int mp p0]
    refine (le_abs_self _).trans ((near_odd (R := R) (L := ‖l‖*R) cp.measurable mp l.continuous.measurable P0 hP neg off po δ0 near
      (fun ζ hζ => ?_) fun ζ => map_neg l ζ).trans_eq (by simp only [v]; ring))
    exact (l.le_opNorm ζ).trans (by gcongr)
  · intro x hx x' hx' e he
    obtain ⟨mp, p0, po, p1, near⟩ := hp x hx
    obtain ⟨mp', p0', po', p1', near'⟩ := hp x' hx'
    let m (ζ : E) : ℝ := min (p x ζ) (p x' (turn e ζ))
    have mm : Measurable m := mp.min (mp'.comp (turn_meas e))
    have m0 (ζ : E) : 0 ≤ m ζ := le_min (p0 ζ) (p0' _)
    have mo (ζ : E) (hζ : R < ‖ζ‖) : m ζ = 0 := le_antisymm ((min_le_left _ _).trans_eq (po ζ hζ)) (m0 ζ)
    have mn (ζ : E) : |m ζ-p₀ ζ| ≤ C₁*h := by
      have n₁ := abs_le.mp (near ζ)
      have n₂ := abs_le.mp (near' (turn e ζ))
      rw [rad (turn e ζ) ζ (turn_norm he ζ)] at n₂
      refine abs_le.mpr ⟨?_, ?_⟩
      · have : p₀ ζ-C₁*h ≤ m ζ := le_min (by linarith) (by linarith)
        linarith
      · have : m ζ ≤ p x ζ := min_le_left _ _
        linarith
    have im : Integrable m := int_of_supp mm (fun ζ _ => bd mn ζ) mo
    refine ⟨dense m, ?_, ?_, ?_, ?_, ?_⟩
    · exact withDensity_mono (.of_forall fun ζ => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    · refine Measure.le_iff.mpr fun A mA => ?_
      rw [Measure.map_apply (turn_meas e) mA, dense, dense, withDensity_apply _ (turn_meas e mA), withDensity_apply _ mA]
      refine (lintegral_mono fun ζ => ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq ?_
      exact (turn_pres he).setLIntegral_comp_preimage mA mp'.ennreal_ofReal
    · rw [measureReal_def, dense_univ im m0, ENNReal.toReal_ofReal (integral_nonneg m0)]
      have i₀ : Integrable p₀ := int_of_supp cp.measurable (fun ζ _ => hP ζ) off
      have e₁ : ∫ ζ, (m ζ-p₀ ζ) = ∫ ζ in closedBall 0 R, (m ζ-p₀ ζ) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ => by
          have hζ : R < ‖ζ‖ := by simpa using hζ
          rw [mo ζ hζ, off ζ hζ, sub_self]]
      have b := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := closedBall (0 : E) R) (f := fun ζ => m ζ-p₀ ζ)
        measure_closedBall_lt_top fun ζ _ => mn ζ
      rw [← e₁, integral_sub im i₀, one, Real.norm_eq_abs] at b
      have b' := (abs_le.mp b).1
      have : C₁*h*v ≤ C₁*v*R*h := by
        have : C₁*h*v*1 ≤ C₁*h*v*R := by gcongr; linarith
        linarith
      change -(C₁*h*v) ≤ _ at b'
      linarith
    · rw [dense_int mm m0]
      refine (min_le_right _ _).trans ?_
      let B := closedBall ((1/2 : ℝ) • e) (1/4)
      let g (ζ : E) : ℝ := if ‖ζ‖ ≤ 1 then ⟪e, ζ⟫^2 else 0
      have g0 (ζ : E) : 0 ≤ g ζ := by simp only [g]; split_ifs <;> positivity
      have mg : Measurable g := Measurable.ite (measurableSet_le measurable_norm measurable_const)
        (Continuous.measurable (by fun_prop)) measurable_const
      have gB (ζ : E) (hζ : ζ ∈ B) : ‖ζ‖ ≤ 1 ∧ 1/16 ≤ g ζ := by
        have d := mem_closedBall_iff_norm.mp hζ
        have n : ‖ζ‖ ≤ 1 := by
          have := norm_add_le (ζ-(1/2 : ℝ) • e) ((1/2 : ℝ) • e)
          rw [sub_add_cancel, norm_smul, he] at this
          norm_num at this
          linarith
        have i : 1/4 ≤ ⟪e, ζ⟫ := by
          have a := (abs_le.mp (abs_real_inner_le_norm e (ζ-(1/2 : ℝ) • e))).1
          rw [he, one_mul, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he] at a
          linarith
        refine ⟨n, ?_⟩
        simp only [g, ite_eq_left n]
        nlinarith
      have e₁ : ∫ ζ, B.indicator (fun _ => c₂/32) ζ = c₄ := by
        rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm]
        simp only [c₄, measureReal_def, Measure.addHaar_closedBall_center]
      have ig : Integrable fun ζ => m ζ*g ζ := by
        refine int_of_supp (mm.mul mg) (R := R) (K := (P+C₁*h)*1) (fun ζ _ => ?_) fun ζ hζ => by simp only [mo ζ hζ, zero_mul]
        rw [abs_mul]
        refine mul_le_mul (bd mn ζ) ?_ (abs_nonneg _) (by positivity)
        rw [abs_of_nonneg (g0 ζ)]
        simp only [g]
        split_ifs with h1
        · have := (abs_real_inner_le_norm e ζ).trans_eq (by rw [he, one_mul])
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (this.trans h1)
        · norm_num
      rw [← e₁]
      refine integral_mono ((integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const measure_closedBall_lt_top.ne)) ig fun ζ => ?_
      by_cases hζ : ζ ∈ B
      · obtain ⟨n, i⟩ := gB ζ hζ
        rw [indicator_of_mem hζ]
        calc c₂/32 = c₂/2*(1/16) := by ring
          _ ≤ m ζ*g ζ := by gcongr; exacts [m0 ζ, large mn ζ (by linarith)]
      · rw [indicator_of_notMem hζ]
        exact mul_nonneg (m0 ζ) (g0 ζ)
    · intro f L mf hf odd
      rw [dense_int mm m0]
      refine (near_odd (R := R) (L := L) cp.measurable mm mf P0 hP neg off mo δ0 mn hf odd).trans ?_
      have L0 : 0 ≤ L := (abs_nonneg _).trans (hf 0 (by rw [norm_zero]; exact R0.le))
      have : C₁*h*L*v*1 ≤ C₁*h*L*v*R := by gcongr; linarith
      change C₁*h*L*v ≤ _
      linarith
  · intro x hx x' hx' d
    obtain ⟨mp, p0, po, p1, near⟩ := hp x hx
    obtain ⟨mp', p0', po', p1', near'⟩ := hp x' hx'
    obtain ⟨τ, nτ, hτ⟩ := inv x hx
    obtain ⟨τ', nτ', hτ'⟩ := inv x' hx'
    have hu : ‖h⁻¹ • (x-x')‖ ≤ 8 := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h0, inv_mul_le_iff₀ h0]; linarith
    refine ⟨κ • volume.restrict (closedBall (0 : E) 1), fun s => τ (s+0), fun s => τ' (s+h⁻¹ • (x-x')),
      Continuous.measurable (by fun_prop), Continuous.measurable (by fun_prop), ?_, ?_, min_le_left _ _, fun s => ?_⟩
    · refine image_le eK.ge nτ (nσ x hx) hτ (by simp) fun A mA => ?_
      rw [eκ]
      exact dense_ge (fun ζ hζ => large near ζ (by linarith)) mA
    · refine image_le eK.ge nτ' (nσ x' hx') hτ' hu fun A mA => ?_
      rw [eκ]
      exact dense_ge (fun ζ hζ => large near' ζ (by linarith)) mA
    · simp only [hτ, hτ', add_zero, smul_add, smul_inv_smul₀ h0.ne']; module
end HarmonicMaps
