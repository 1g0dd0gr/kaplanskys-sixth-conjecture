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

public import LeanK6.Rigidity.Cohomology.Sphere.SmallPerturbation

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


open scoped ComplexConjugate

namespace Differential

abbrev Matrix := ℂ →L[ℝ] ℂ

def linear (A : Matrix) : ℂ := (A 1 - Complex.I * A Complex.I) / 2

def antilinear (A : Matrix) : ℂ := (A 1 + Complex.I * A Complex.I) / 2

theorem linear_cont : Continuous linear :=
  ((continuous_id.clm_apply continuous_const).sub
    (continuous_const.mul (continuous_id.clm_apply continuous_const))).div_const _

theorem antilinear_cont : Continuous antilinear :=
  ((continuous_id.clm_apply continuous_const).add
    (continuous_const.mul (continuous_id.clm_apply continuous_const))).div_const _

theorem decompose (A : Matrix) (z : ℂ) :
    A z = linear A * z + antilinear A * conj z := by
  have hr : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  have hu : A z = z.re • A 1 + z.im • A Complex.I := by
    conv_lhs => rw [← hr,map_add,map_smul,map_smul]
  have hk : conj z = z.re - z.im * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z,map_add,map_mul,Complex.conj_ofReal,
      Complex.conj_ofReal,Complex.conj_I,mul_neg,← sub_eq_add_neg]
  rw [hu,hk,linear,antilinear,Complex.real_smul,Complex.real_smul]
  conv_rhs => lhs; rhs; rw [← Complex.re_add_im z]
  linear_combination (z.im * A Complex.I) * Complex.I_sq

theorem unequal (A : Matrix) (h : Function.Injective A) :
    ‖antilinear A‖ ≠ ‖linear A‖ := by
  intro he
  let a := linear A
  let b := antilinear A
  have hzero (z : ℂ) (hz : a*z + b*conj z = 0) : z = 0 := by
    apply h
    rw [decompose,map_zero]
    exact hz
  have hk : a * conj a = b * conj b := by
    rw [Complex.mul_conj',Complex.mul_conj',show ‖b‖ = ‖a‖ from he]
  have h₁ : conj a - b = 0 := by
    apply hzero
    rw [map_sub,starRingEnd_self_apply]
    linear_combination hk
  have h₂ : conj a + b = 0 := by
    apply (mul_eq_zero.mp (hzero (Complex.I * (conj a + b)) ?_)).resolve_left Complex.I_ne_zero
    rw [map_mul,map_add,starRingEnd_self_apply,Complex.conj_I]
    linear_combination Complex.I * hk
  have h₃ : b = 0 := by linear_combination (h₂ - h₁) / 2
  have h₄ : a = 0 := by simpa [h₃] using h₁
  exact one_ne_zero (hzero 1 (by rw [h₃,h₄,zero_mul,zero_mul,add_zero]))

theorem of_multiplier {A : Matrix} {a : ℂ} (h : ∀ z, A z = a * z) :
    linear A = a ∧ antilinear A = 0 := by
  rw [linear,antilinear,h,h]
  constructor
  · linear_combination (-a / 2) * Complex.I_sq
  · linear_combination (a / 2) * Complex.I_sq

theorem positive {A : I → Matrix} (hc : Continuous A) (h₀ : ∀ z, A 0 z = z)
    (h : ∀ t, Function.Injective (A t)) (s : I) :
    ‖antilinear (A s)‖ < ‖linear (A s)‖ := by
  obtain ⟨he,hk⟩ := of_multiplier (A := A 0) (a := 1) (by simp [h₀])
  have hstart : ‖antilinear (A 0)‖ ≤ ‖linear (A 0)‖ := by
    rw [he,hk,norm_zero]
    exact norm_nonneg _
  by_contra! ha
  obtain ⟨t,ht⟩ := intermediate_value_univ₂ (antilinear_cont.comp hc).norm
    (linear_cont.comp hc).norm (a := 0) (b := s) hstart ha
  exact unequal (A t) (h t) ht

theorem small_norm {A B : Matrix} (ha : ‖antilinear A‖ < ‖linear A‖)
    (hb : ∀ z, B z = A z / linear A - z) : ‖B‖ < 1 := by
  have hp := (norm_nonneg _).trans_lt ha
  have hn := norm_pos_iff.mp hp
  refine (B.opNorm_le_bound (norm_nonneg (antilinear A / linear A)) ?_).trans_lt ?_
  · intro z
    have e : B z = (antilinear A / linear A) * conj z := by
      rw [hb,decompose]
      field_simp
      ring
    rw [e,norm_mul,Complex.norm_conj]
  rw [norm_div]
  exact (div_lt_one hp).mpr ha

end Differential


end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
