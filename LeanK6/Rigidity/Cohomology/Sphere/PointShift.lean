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

public import LeanK6.Rigidity.Cohomology.Sphere.ProjectiveOrder
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval

namespace FramedMotion

namespace Local

def weight (r : ℝ) (z : ℂ) : ℝ := max (r - max (‖z‖ - r) 0) 0

theorem weight_inner {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    weight r z = r := by
  rw [weight,max_eq_right (sub_nonpos.mpr hz),sub_zero,max_eq_left hr.le]

theorem weight_outer {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 2*r ≤ ‖z‖) :
    weight r z = 0 := by
  rw [weight,max_eq_left (show 0 ≤ ‖z‖ - r by linarith)]
  exact max_eq_right (by linarith)

theorem weight_bound_sub (r : ℝ) (z w : ℂ) :
    ‖(weight r z : ℂ) - weight r w‖ ≤ ‖z - w‖ := by
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,weight,weight]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact abs_norm_sub_norm_le z w

open scoped ContDiff NNReal

def bump (r : ℝ) : ContDiffBump (0 : ℂ) :=
  if hr : 0 < r then ⟨r,2*r,hr,by linarith⟩ else ⟨1,2,one_pos,by norm_num⟩

def amplitude (r : ℝ) (z : ℂ) : ℂ := (r : ℂ) * (bump r z : ℂ)

def grip (r : ℝ) (z : ℂ) : ℂ := amplitude r z * z

theorem amplitude_inner {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    amplitude r z = r := by
  have h : z ∈ Metric.closedBall 0 (bump r).rIn := by
    simp [Metric.mem_closedBall,bump,hr,hz]
  rw [amplitude,(bump r).one_of_mem_closedBall h,Complex.ofReal_one,mul_one]

theorem amplitude_outer {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 2*r ≤ ‖z‖) :
    amplitude r z = 0 := by
  have h : (bump r).rOut ≤ dist z 0 := by simp [bump,hr,hz]
  rw [amplitude,(bump r).zero_of_le_dist h,Complex.ofReal_zero,mul_zero]

theorem amplitude_smooth (r : ℝ) : ContDiff ℝ ∞ (amplitude r) :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (bump r).contDiff)

theorem amplitude_support (r : ℝ) : HasCompactSupport (amplitude r) :=
  ((bump r).hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_left
    (f := fun _ => (r : ℂ))

theorem grip_smooth (r : ℝ) : ContDiff ℝ ∞ (grip r) := (amplitude_smooth r).mul contDiff_id

theorem amplitude_bound (r : ℝ) : ∃ C, LipschitzWith C (amplitude r) :=
  ContDiff.lipschitzWith_of_hasCompactSupport (amplitude_support r) (amplitude_smooth r) (by simp)

theorem grip_bound (r : ℝ) : ∃ C, LipschitzWith C (grip r) :=
  ContDiff.lipschitzWith_of_hasCompactSupport ((amplitude_support r).mul_right (f' := id))
    (grip_smooth r) (by simp)

def amplitudeCost (r : ℝ) : ℝ≥0 := (amplitude_bound r).choose
def gripCost (r : ℝ) : ℝ≥0 := (grip_bound r).choose

def correction (r : ℝ) (d a z : ℂ) : ℂ := d * amplitude r z + a * grip r z

theorem correction_continuous (r : ℝ) :
    Continuous (fun v : ℂ × ℂ × ℂ => correction r v.1 v.2.1 v.2.2) :=
  (continuous_fst.mul ((amplitude_smooth r).continuous.comp
    (continuous_snd.comp continuous_snd))).add ((continuous_fst.comp continuous_snd).mul
      ((grip_smooth r).continuous.comp (continuous_snd.comp continuous_snd)))

theorem correction_smooth (r : ℝ) (d a : ℂ) : ContDiff ℝ ∞ (correction r d a) :=
  (contDiff_const.mul (amplitude_smooth r)).add (contDiff_const.mul (grip_smooth r))

theorem correction_inner {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ r) (d a : ℂ) :
    correction r d a z = d * r + a * (r * z) := by
  rw [correction,grip,amplitude_inner hr hz]

theorem correction_outer {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 2*r ≤ ‖z‖) (d a : ℂ) :
    correction r d a z = 0 := by
  simp [correction,grip,amplitude_outer hr hz]

theorem correction_bound (r : ℝ) (d a z w : ℂ) :
    ‖correction r d a z - correction r d a w‖ ≤
      (‖d‖ * amplitudeCost r + ‖a‖ * gripCost r)*‖z-w‖ := by
  rw [correction,correction,add_sub_add_comm,← mul_sub,← mul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,add_mul,mul_assoc,mul_assoc]
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((amplitude_bound r).choose_spec.norm_sub_le _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left ((grip_bound r).choose_spec.norm_sub_le _ _) (norm_nonneg _))

theorem perturb_bijective {f : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hf : ∀ z w, ‖f z - f w‖ ≤ r * ‖z-w‖) :
    Function.Bijective (fun z => z + f z) := by
  have hc (u : ℂ) : ContractingWith ⟨r,hr⟩ (fun z => u - f z) := by
    refine ⟨NNReal.coe_lt_one.mp hr',LipschitzWith.of_dist_le_mul ?_⟩
    intro z w
    rw [dist_sub_left,dist_eq_norm,dist_eq_norm]
    exact hf z w
  constructor
  · intro z w h
    exact (hc (w + f w)).fixedPoint_unique' (sub_eq_iff_eq_add.mpr h.symm)
      (sub_eq_iff_eq_add.mpr rfl)
  · intro u
    refine ⟨_,(sub_eq_iff_eq_add.mp (hc u).fixedPoint_isFixedPt).symm⟩

end Local

open scoped ContDiff

structure PlaneRegular (f : ℂ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  nonsingular : ∀ z, Function.Injective (fderiv ℝ f z)

namespace PlaneRegular

variable {f g : ℂ → ℂ}

theorem id_regular : PlaneRegular id :=
  ⟨contDiff_id,fun _ => by rw [fderiv_id]; exact Function.injective_id⟩

theorem differentiable (h : PlaneRegular f) : Differentiable ℝ f :=
  h.smooth.differentiable (by simp)

theorem comp (hf : PlaneRegular f) (hg : PlaneRegular g) : PlaneRegular (f ∘ g) := by
  refine ⟨hf.smooth.comp hg.smooth,fun z => ?_⟩
  rw [((hf.differentiable _).hasFDerivAt.comp z (hg.differentiable _).hasFDerivAt).fderiv]
  exact (hf.nonsingular _).comp (hg.nonsingular _)

theorem inverse (e : ℂ ≃ₜ ℂ) (h : PlaneRegular e) : ContDiff ℝ ∞ e.symm := by
  let A (z : ℂ) := (LinearEquiv.ofInjectiveEndo
    (fderiv ℝ e z).toLinearMap (h.nonsingular z)).toContinuousLinearEquiv
  exact e.contDiff_symm (f₀' := A) (fun z => (h.differentiable z).hasFDerivAt) h.smooth

theorem perturbation (h : ContDiff ℝ ∞ f) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hf : ∀ z w, ‖f z - f w‖ ≤ r * ‖z-w‖) : PlaneRegular (fun z => z + f z) := by
  have hk : LipschitzWith ⟨r,hr⟩ f :=
    LipschitzWith.of_dist_le_mul fun z w => by rw [dist_eq_norm,dist_eq_norm]; exact hf z w
  refine ⟨contDiff_id.add h,fun z => ?_⟩
  have hd := (h.differentiable (by simp) z).hasFDerivAt
  change Function.Injective (fderiv ℝ (id+f) z)
  rw [((hasFDerivAt_id (𝕜 := ℝ) z).add hd).fderiv]
  have hb : ‖fderiv ℝ f z‖ ≤ r := norm_fderiv_le_of_lipschitz ℝ hk
  intro u v e
  change u + fderiv ℝ f z u = v + fderiv ℝ f z v at e
  by_contra huv
  have he : fderiv ℝ f z (u-v) = v-u := by
    rw [map_sub]
    linear_combination e
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
  have ht := ((fderiv ℝ f z).le_opNorm (u-v)).trans_lt
    (mul_lt_mul_of_pos_right (hb.trans_lt hr') hp)
  rw [he,norm_sub_rev v,one_mul] at ht
  exact lt_irrefl _ ht

end PlaneRegular

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
