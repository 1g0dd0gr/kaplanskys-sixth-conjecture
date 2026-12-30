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

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The oscillation from the short distances

On a convex set the mean square of the distance of two values of a map is
bounded by the mean square for points at a small distance. -/
noncomputable section
namespace HarmonicMaps
open MeasureTheory Set Metric Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- A change of the variables. -/
theorem lint_change {φ : E → E → ENNReal} (mφ : Measurable fun z : E × E => φ z.1 z.2) {N : ℕ} (N0 : 0 < N) (j : ℕ) :
    ∫⁻ z, ∫⁻ z' : E, φ (z+(j/N : ℝ) • (z'-z)) (z+((j+1)/N : ℝ) • (z'-z)) = ENNReal.ofReal (N^finrank ℝ E)*∫⁻ z, ∫⁻ z' : E, φ z z' := by
  have N0' : (N : ℝ) ≠ 0 := by positivity
  have inner (z : E) : ∫⁻ z' : E, φ (z+(j/N : ℝ) • (z'-z)) (z+((j+1)/N : ℝ) • (z'-z)) =
      ENNReal.ofReal (N^finrank ℝ E)*∫⁻ v : E, φ (z+(j : ℝ) • v) (z+(j : ℝ) • v+v) := by
    rw [lintegral_sub_right_eq_self (fun w => φ (z+(j/N : ℝ) • w) (z+((j+1)/N : ℝ) • w)) z]
    have m : (volume : Measure E) = ENNReal.ofReal (N^finrank ℝ E) • (volume : Measure E).map ((N : ℝ) • ·) := by
      rw [Measure.map_addHaar_smul _ N0', smul_smul, abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
        mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_smul]
    conv_lhs => rw [m]
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_map (by fun_prop) (by fun_prop)]
    congr 1
    refine lintegral_congr fun v => ?_
    congr 1
    · rw [smul_smul, div_mul_cancel₀ _ N0']
    · rw [smul_smul, div_mul_cancel₀ _ N0', add_smul, one_smul, add_assoc]
  simp only [inner]
  rw [lintegral_const_mul _ (by fun_prop)]
  congr 1
  rw [lintegral_lintegral_swap (by fun_prop)]
  have (v : E) : ∫⁻ z : E, φ (z+(j : ℝ) • v) (z+(j : ℝ) • v+v) = ∫⁻ y : E, φ y (y+v) :=
    lintegral_add_right_eq_self (fun y => φ y (y+v)) _
  simp only [this]
  rw [lintegral_lintegral_swap (by fun_prop)]
  exact lintegral_congr fun y => lintegral_add_left_eq_self (fun z => φ y z) y

theorem chain {Y : Type*} [PseudoMetricSpace Y] {f : E → Y} (cf : Continuous f) {U : Set E} (hU : Convex ℝ U) (mU : MeasurableSet U)
    {D : ℝ} (hD : ∀ z ∈ U, ∀ z' ∈ U, ‖z'-z‖ ≤ D) {N : ℕ} (N0 : 0 < N) :
    ∫⁻ z in U, ∫⁻ z' in U, ENNReal.ofReal (dist (f z) (f z')^2) ≤ ENNReal.ofReal (N^(finrank ℝ E+2))*
      ∫⁻ z in U, ∫⁻ z' in U, if ‖z'-z‖ ≤ D/N then ENNReal.ofReal (dist (f z) (f z')^2) else 0 := by
  classical
  have N0' : (0 : ℝ) < N := by positivity
  let g (z z' : E) : ENNReal := if ‖z'-z‖ ≤ D/N then ENNReal.ofReal (dist (f z) (f z')^2) else 0
  let φ (z z' : E) : ENNReal := if z ∈ U ∧ z' ∈ U then g z z' else 0
  have mφ : Measurable fun z : E × E => φ z.1 z.2 := by
    refine Measurable.ite ((mU.preimage measurable_fst).inter (mU.preimage measurable_snd)) ?_ measurable_const
    refine Measurable.ite (measurableSet_le (by fun_prop) measurable_const) ?_ measurable_const
    exact (Continuous.measurable (by fun_prop)).ennreal_ofReal
  have eφ : ∫⁻ z in U, ∫⁻ z' in U, g z z' = ∫⁻ z, ∫⁻ z', φ z z' := by
    rw [← lintegral_indicator mU]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz, ← lintegral_indicator mU]
      refine lintegral_congr fun z' => ?_
      by_cases hz' : z' ∈ U
      · rw [indicator_of_mem hz']; simp only [φ, hz, hz', and_self, ite_true]
      · rw [indicator_of_notMem hz']; simp only [φ, hz', and_false, ite_false]
    · rw [indicator_of_notMem hz]; simp only [φ, hz, false_and, ite_false, lintegral_zero]
  let p (j : ℕ) (z z' : E) : E := z+(j/N : ℝ) • (z'-z)
  have pU {j : ℕ} (hj : j ≤ N) {z z' : E} (hz : z ∈ U) (hz' : z' ∈ U) : p j z z' ∈ U :=
    hU.add_smul_sub_mem hz hz' ⟨by positivity, (div_le_one N0').mpr (by exact_mod_cast hj)⟩
  have point (z : E) (hz : z ∈ U) (z' : E) (hz' : z' ∈ U) : ENNReal.ofReal (dist (f z) (f z')^2) ≤
      ∑ j ∈ Finset.range N, ENNReal.ofReal N*φ (z+(j/N : ℝ) • (z'-z)) (z+((j+1)/N : ℝ) • (z'-z)) := by
    have t := dist_le_range_sum_dist (fun j => f (p j z z')) N
    have e₀ : p 0 z z' = z := by simp [p]
    have e₁ : p N z z' = z' := by simp [p, div_self N0'.ne']
    rw [e₀, e₁] at t
    have t' := (pow_le_pow_left₀ dist_nonneg t 2).trans (sq_sum_le_card_mul_sum_sq (s := Finset.range N)
      (f := fun j => dist (f (p j z z')) (f (p (j+1) z z'))))
    rw [Finset.card_range, Finset.mul_sum] at t'
    refine (ENNReal.ofReal_le_ofReal t').trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    rw [ENNReal.ofReal_mul N0'.le]
    gcongr
    have u₁ := pU hj.le hz hz'
    have u₂ := pU (Nat.succ_le_of_lt hj) hz hz'
    have e : p (j+1) z z' = z+((j+1)/N : ℝ) • (z'-z) := by simp only [p, Nat.cast_add, Nat.cast_one]
    have d : ‖p (j+1) z z'-p j z z'‖ ≤ D/N := by
      have : p (j+1) z z'-p j z z' = (1/N : ℝ) • (z'-z) := by rw [e]; simp only [p]; module
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hD z hz z' hz') N0'.le
    rw [← e]
    change _ ≤ φ (p j z z') (p (j+1) z z')
    simp only [φ, g, u₁, u₂, d, and_self, ite_true]
    exact le_rfl
  calc ∫⁻ z in U, ∫⁻ z' in U, ENNReal.ofReal (dist (f z) (f z')^2)
      ≤ ∫⁻ z in U, ∫⁻ z' in U, ∑ j ∈ Finset.range N, ENNReal.ofReal N*φ (z+(j/N : ℝ) • (z'-z)) (z+((j+1)/N : ℝ) • (z'-z)) :=
        setLIntegral_mono' mU fun z hz => setLIntegral_mono' mU fun z' hz' => point z hz z' hz'
    _ ≤ ∫⁻ z, ∫⁻ z' : E, ∑ j ∈ Finset.range N, ENNReal.ofReal N*φ (z+(j/N : ℝ) • (z'-z)) (z+((j+1)/N : ℝ) • (z'-z)) :=
        (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun z => setLIntegral_le_lintegral _ _)
    _ = ∑ j ∈ Finset.range N, ENNReal.ofReal N*∫⁻ z, ∫⁻ z' : E, φ (z+(j/N : ℝ) • (z'-z)) (z+((j+1)/N : ℝ) • (z'-z)) := by
        have m (j : ℕ) : Measurable fun x : E × E => φ (x.1+(j/N : ℝ) • (x.2-x.1)) (x.1+((j+1)/N : ℝ) • (x.2-x.1)) :=
          mφ.comp (Continuous.measurable (by fun_prop) : Measurable fun x : E × E => (x.1+(j/N : ℝ) • (x.2-x.1), x.1+((j+1)/N : ℝ) • (x.2-x.1)))
        have e (z : E) : ∫⁻ z' : E, ∑ j ∈ Finset.range N, ENNReal.ofReal N*φ (z+(j/N : ℝ) • (z'-z)) (z+((j+1)/N : ℝ) • (z'-z)) =
            ∑ j ∈ Finset.range N, ENNReal.ofReal N*∫⁻ z' : E, φ (z+(j/N : ℝ) • (z'-z)) (z+((j+1)/N : ℝ) • (z'-z)) := by
          have m' (j : ℕ) : Measurable fun z' : E => φ (z+(j/N : ℝ) • (z'-z)) (z+((j+1)/N : ℝ) • (z'-z)) :=
            (m j).comp (measurable_prodMk_left (x := z))
          rw [lintegral_finsetSum _ fun j _ => (m' j).const_mul _]
          exact Finset.sum_congr rfl fun j _ => lintegral_const_mul _ (m' j)
        simp only [e]
        rw [lintegral_finsetSum _ fun j _ => (m j).lintegral_prod_right'.const_mul _]
        exact Finset.sum_congr rfl fun j _ => lintegral_const_mul _ (m j).lintegral_prod_right'
    _ = ENNReal.ofReal (N^(finrank ℝ E+2))*∫⁻ z in U, ∫⁻ z' in U, g z z' := by
        simp only [lint_change mφ N0, Finset.sum_const, Finset.card_range, nsmul_eq_mul, eφ]
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul N0'.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring
end HarmonicMaps
