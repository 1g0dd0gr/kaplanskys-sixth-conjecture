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

public import LeanK6.Rigidity.HarmonicForms.Net
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # A smooth maximum

`crest v` is the average of the maximum of `v - t` over small `t`. It is smooth,
symmetric, compatible with a shift of all entries, and it does not depend on
entries which are smaller than another entry by more than two. -/
noncomputable section
namespace HarmonicMaps.Coincide
open Module Metric Set Filter Topology MeasureTheory
open scoped ContDiff

variable {ι : Type} [Fintype ι] [Nonempty ι]

instance : (volume : Measure (ι → ℝ)).IsNegInvariant := inferInstanceAs (Measure.pi _).IsNegInvariant

/-- The largest entry. -/
def top (v : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty v
theorem le_top (v : ι → ℝ) (i : ι) : v i ≤ top v := Finset.le_sup' v (Finset.mem_univ i)
theorem top_le {v : ι → ℝ} {s : ℝ} (h : ∀ i, v i ≤ s) : top v ≤ s := Finset.sup'_le _ _ fun i _ => h i
theorem top_mem (v : ι → ℝ) : ∃ i, top v = v i := by
  obtain ⟨i,-,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  exact ⟨i,h⟩

theorem top_lip (v v' : ι → ℝ) : |top v-top v'| ≤ ‖v-v'‖ := by
  have k : ∀ v v' : ι → ℝ, top v-top v' ≤ ‖v-v'‖ := fun v v' => by
    obtain ⟨i,h⟩ := top_mem v
    have h₁ := (le_abs_self _).trans (norm_le_pi_norm (v-v') i)
    have h₂ := le_top v' i
    rw [Pi.sub_apply] at h₁
    linarith
  refine abs_le.mpr ⟨?_,k v v'⟩
  have := k v' v
  rw [norm_sub_rev] at this
  linarith

theorem top_cont : Continuous (top : (ι → ℝ) → ℝ) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun v v' => by
    rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm]; exact top_lip v v').continuous

/-- The weight of the average. -/
def wt (t : ι → ℝ) : ℝ := Real.smoothTransition (1-∑ i, t i^2)

theorem wt_smooth : ContDiff ℝ ∞ (wt : (ι → ℝ) → ℝ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (ContDiff.sum fun i _ => (contDiff_apply (𝕜 := ℝ) (F' := fun _ : ι => ℝ) i).pow 2))

theorem wt_nonneg (t : ι → ℝ) : 0 ≤ wt t := Real.smoothTransition.nonneg _

theorem wt_small {t : ι → ℝ} (h : wt t ≠ 0) (i : ι) : |t i| ≤ 1 := by
  have h₁ : 0 < 1-∑ i, t i^2 := by
    by_contra h'
    exact h (Real.smoothTransition.zero_of_nonpos (not_lt.mp h'))
  have h₂ := Finset.single_le_sum (f := fun i => t i^2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)

theorem wt_compact : HasCompactSupport (wt : (ι → ℝ) → ℝ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun t h => ?_
  rw [mem_closedBall_zero_iff]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => wt_small h i

theorem wt_int : Integrable (wt : (ι → ℝ) → ℝ) := wt_smooth.continuous.integrable_of_hasCompactSupport wt_compact

theorem wt_pos : 0 < ∫ t : ι → ℝ, wt t := by
  refine wt_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero wt_compact wt_nonneg (x := 0) ?_
  simp [wt]

/-- The smooth maximum. -/
def crest (v : ι → ℝ) : ℝ := (∫ t : ι → ℝ, wt t)⁻¹*∫ t, wt t*top (v-t)

theorem crest_smooth : ContDiff ℝ ∞ (crest : (ι → ℝ) → ℝ) := by
  have h : ContDiff ℝ ∞ (convolution (wt : (ι → ℝ) → ℝ) top (ContinuousLinearMap.mul ℝ ℝ) volume) :=
    wt_compact.contDiff_convolution_left _ wt_smooth top_cont.locallyIntegrable
  exact contDiff_const.mul h

theorem int_top (v : ι → ℝ) : Integrable fun t : ι → ℝ => wt t*top (v-t) :=
  (wt_smooth.continuous.mul (top_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    wt_compact.mul_right

theorem crest_mono {v v' : ι → ℝ} (h : ∀ t, wt t ≠ 0 → top (v-t) ≤ top (v'-t)) : crest v ≤ crest v' := by
  refine mul_le_mul_of_nonneg_left (integral_mono (int_top v) (int_top v') fun t => ?_) (inv_nonneg.mpr wt_pos.le)
  by_cases h' : wt t = 0
  · simp [h']
  · exact mul_le_mul_of_nonneg_left (h t h') (wt_nonneg t)

theorem crest_shift (v : ι → ℝ) (s : ℝ) : crest (fun i => v i+s) = crest v+s := by
  have h : ∀ t : ι → ℝ, wt t*top ((fun i => v i+s)-t) = wt t*top (v-t)+wt t*s := fun t => by
    rw [← mul_add]; congr 1
    refine le_antisymm (top_le fun i => ?_) ?_
    · have := le_top (v-t) i; simp only [Pi.sub_apply] at this ⊢; linarith
    · obtain ⟨i,hi⟩ := top_mem (v-t)
      have := le_top ((fun i => v i+s)-t) i; simp only [Pi.sub_apply] at this hi; linarith
  have p := (wt_pos (ι := ι)).ne'
  rw [crest,crest]
  simp_rw [h]
  rw [integral_add (int_top v) (wt_int.mul_const s),integral_mul_const]
  field_simp

/-- Entries which are far below another entry do not matter. -/
theorem crest_congr {v v' : ι → ℝ} (G : Set ι) (e : ∀ i ∈ G, v i = v' i) (h : ∀ i ∉ G, ∃ j, v i+2 < v j)
    (h' : ∀ i ∉ G, ∃ j, v' i+2 < v' j) : crest v = crest v' := by
  have k : ∀ v v' : ι → ℝ, (∀ i ∈ G, v i = v' i) → (∀ i ∉ G, ∃ j, v i+2 < v j) → crest v ≤ crest v' := by
    intro v v' e h
    refine crest_mono fun t ht => ?_
    obtain ⟨i,hi⟩ := top_mem (v-t)
    by_cases g : i ∈ G
    · have := le_top (v'-t) i
      rw [hi,Pi.sub_apply,e i g]; exact this
    · obtain ⟨j,hj⟩ := h i g
      have h₁ := le_top (v-t) j
      have h₂ := abs_le.mp (wt_small ht i)
      have h₃ := abs_le.mp (wt_small ht j)
      rw [hi] at h₁
      simp only [Pi.sub_apply] at h₁
      linarith
  exact le_antisymm (k v v' e h) (k v' v (fun i g => (e i g).symm) h')

theorem crest_perm (π : ι ≃ ι) (v : ι → ℝ) : crest (fun i => v (π i)) = crest v := by
  have m := volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) π
  have a : ∀ (t : ι → ℝ) i, (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) π t) (π i) = t i := fun t i =>
    Equiv.piCongrLeft_apply_apply (fun _ : ι => ℝ) π t i
  rw [crest,crest,← m.integral_comp' (g := fun t => wt t*top (v-t))]
  congr 2; funext t
  have h₁ : wt (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) π t) = wt t := by
    rw [wt,wt,← Equiv.sum_comp π]; simp_rw [a]
  rw [h₁]; congr 1
  refine le_antisymm (top_le fun i => ?_) (top_le fun i => ?_)
  · have := le_top (v-MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) π t) (π i)
    rwa [Pi.sub_apply,a] at this
  · obtain ⟨j,rfl⟩ := π.surjective i
    rw [Pi.sub_apply,a]
    exact le_top ((fun i => v (π i))-t) j

/-- The smooth maximum of convex functions is convex. -/
theorem crest_convex {V : Type} [AddCommGroup V] [Module ℝ V] {a : ι → V → ℝ} (h : ∀ i, ConvexOn ℝ univ (a i)) :
    ConvexOn ℝ univ fun x => crest fun i => a i x := by
  refine ⟨convex_univ,fun x _ y _ p q hp hq pq => ?_⟩
  simp only [smul_eq_mul]
  have k : crest (fun i => a i (p•x+q•y)) ≤
      (∫ t : ι → ℝ, wt t)⁻¹*∫ t, (p*(wt t*top ((fun i => a i x)-t))+q*(wt t*top ((fun i => a i y)-t))) := by
    refine mul_le_mul_of_nonneg_left (integral_mono (int_top _) (((int_top _).const_mul p).add ((int_top _).const_mul q))
      fun t => ?_) (inv_nonneg.mpr wt_pos.le)
    have : top ((fun i => a i (p•x+q•y))-t) ≤ p*top ((fun i => a i x)-t)+q*top ((fun i => a i y)-t) := by
      refine top_le fun i => ?_
      have h₁ := (h i).2 (mem_univ x) (mem_univ y) hp hq pq
      have h₂ := mul_le_mul_of_nonneg_left (le_top ((fun i => a i x)-t) i) hp
      have h₃ := mul_le_mul_of_nonneg_left (le_top ((fun i => a i y)-t) i) hq
      simp only [smul_eq_mul,Pi.sub_apply] at h₁ h₂ h₃ ⊢
      have : t i = p*t i+q*t i := by rw [← add_mul,pq,one_mul]
      linarith
    have := mul_le_mul_of_nonneg_left this (wt_nonneg t)
    beta_reduce
    linarith
  refine k.trans (le_of_eq ?_)
  rw [integral_add ((int_top _).const_mul p) ((int_top _).const_mul q),integral_const_mul,integral_const_mul,crest,crest]
  ring

/-- The first derivative of the smooth maximum is bounded by one. -/
theorem crest_first (v : ι → ℝ) : ‖fderiv ℝ crest v‖ ≤ 1 := by
  have h : LipschitzWith 1 (crest : (ι → ℝ) → ℝ) := LipschitzWith.of_dist_le_mul fun v v' => by
    rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm]
    have k : ∀ v v' : ι → ℝ, crest v ≤ crest v'+‖v-v'‖ := fun v v' => by
      rw [← crest_shift]
      refine crest_mono fun t _ => top_le fun i => ?_
      have h₁ := (le_abs_self _).trans (norm_le_pi_norm (v-v') i)
      have h₂ := le_top ((fun i => v' i+‖v-v'‖)-t) i
      simp only [Pi.sub_apply] at h₁ h₂ ⊢
      linarith
    have := k v v'
    have h' := k v' v
    rw [norm_sub_rev] at h'
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact_mod_cast norm_fderiv_le_of_lipschitz ℝ h

/-- The second derivative of the smooth maximum is bounded. -/
theorem crest_second : ∃ C, 0 ≤ C ∧ ∀ v : ι → ℝ, ‖fderiv ℝ (fderiv ℝ crest) v‖ ≤ C := by
  let L := ContinuousLinearMap.precompL (ι → ℝ) (ContinuousLinearMap.mul ℝ ℝ)
  have cD : Continuous (fderiv ℝ (wt : (ι → ℝ) → ℝ)) := wt_smooth.continuous_fderiv (by simp)
  have sD : HasCompactSupport (fderiv ℝ (wt : (ι → ℝ) → ℝ)) := wt_compact.fderiv ℝ
  have iD : Integrable fun t : ι → ℝ => ‖fderiv ℝ wt t‖ := (cD.integrable_of_hasCompactSupport sD).norm
  let I := (∫ t : ι → ℝ, wt t)⁻¹
  have hI : 0 ≤ I := inv_nonneg.mpr wt_pos.le
  have d : ∀ v : ι → ℝ, fderiv ℝ crest v = I•∫ t, L (fderiv ℝ wt t) (top (v-t)) := fun v =>
    ((wt_compact.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) (wt_smooth.of_le (by simp))
      top_cont.locallyIntegrable v).const_mul I).fderiv
  have i : ∀ v : ι → ℝ, Integrable fun t => L (fderiv ℝ wt t) (top (v-t)) := fun v => by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (L.continuous.comp cD).clm_apply (top_cont.comp (continuous_const.sub continuous_id))
    · refine sD.mono fun t ht h' => ht ?_
      have : fderiv ℝ wt t = 0 := h'
      simp [this]
  have nL : ∀ (f : (ι → ℝ) →L[ℝ] ℝ) (s : ℝ), ‖L f s‖ ≤ ‖f‖*‖s‖ := fun f s =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
      change ‖f x*s‖ ≤ _
      rw [norm_mul]
      nlinarith [f.le_opNorm x,norm_nonneg s,mul_le_mul_of_nonneg_right (f.le_opNorm x) (norm_nonneg s)]
  let C := I*∫ t : ι → ℝ, ‖fderiv ℝ wt t‖
  have hC : 0 ≤ C := mul_nonneg hI (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨C,hC,fun v => ?_⟩
  have h : LipschitzWith C.toNNReal (fderiv ℝ (crest : (ι → ℝ) → ℝ)) := LipschitzWith.of_dist_le_mul fun v v' => by
    have e : fderiv ℝ crest v-fderiv ℝ crest v' = I•∫ t, (L (fderiv ℝ wt t) (top (v-t))-L (fderiv ℝ wt t) (top (v'-t))) := by
      rw [d,d,integral_sub (i v) (i v')]
      exact (smul_sub I _ _).symm
    rw [Real.coe_toNNReal C hC,dist_eq_norm,dist_eq_norm,e,norm_smul,Real.norm_of_nonneg hI]
    change _ ≤ I*(∫ t : ι → ℝ, ‖fderiv ℝ wt t‖)*‖v-v'‖
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hI
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (iD.mul_const _) (Eventually.of_forall fun t => ?_)
    rw [← map_sub]
    refine (nL _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have := top_lip (v-t) (v'-t)
    rwa [sub_sub_sub_cancel_right] at this
  exact (norm_fderiv_le_of_lipschitz ℝ h).trans_eq (Real.coe_toNNReal C hC)

end HarmonicMaps.Coincide
