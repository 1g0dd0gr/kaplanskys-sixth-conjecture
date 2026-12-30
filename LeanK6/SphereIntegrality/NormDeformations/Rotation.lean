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
public import LeanK6.SphereIntegrality.NormDeformations.Directions

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open scoped RealInnerProductSpace
open Complex
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Covec (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ

def J (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] : E →L[ℝ] E :=
  I • ContinuousLinearMap.id ℝ E

def bend (δ : ℝ) (f : Covec E) : Covec E := f - δ • f.comp (J E)

theorem bend_apply (δ : ℝ) (f : Covec E) (x : E) :
    bend δ f x = f x - δ * f (I • x) := rfl

theorem rotated_lower (f : Covec E) (ne : f ≠ 0) {a b r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, |a*f x - b*f (I • x)| ≤ r*‖f‖*‖x‖) :
    a^2+b^2 ≤ r*(|a|+|b|) := by
  have w : ‖(a^2+b^2) • f‖ ≤ r*(|a|+|b|)*‖f‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    have e := h (I • x)
    rw [smul_smul,I_mul_I,neg_one_smul,map_neg,norm_smul,norm_I,one_mul] at e
    change ‖(a^2+b^2) * f x‖ ≤ _
    rw [Real.norm_eq_abs,show (a^2+b^2) * f x =
      a*(a*f x-b*f (I • x))+b*(a*f (I • x)-b* -f x) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul b]
    exact (add_le_add (mul_le_mul_of_nonneg_left (h x) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left e (abs_nonneg _))).trans_eq (by ring)
  rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ a^2+b^2 by positivity)] at w
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr ne)).mp w

theorem pair_arithmetic {δ η c l : ℝ} (p : 0 < δ) (d : δ ≤ 1) (h : 0 ≤ c)
    (e : |l| * η ≤ δ/16) :
    |l| * (η+c*δ/16) * (|1+l*c| + |l*c*δ|) < (1+l*c)^2 + (l*c*δ)^2 := by
  let a := |1+l*c|
  let b := |l*c*δ|
  have a₀ : 0 ≤ a := abs_nonneg _
  have bo : b = |l| * c * δ := by unfold b; rw [abs_mul,abs_mul,abs_of_nonneg h,abs_of_pos p]
  have u : δ ≤ a+b := by
    have g : 1 ≤ a+|l*c| := by unfold a; linarith [le_abs_self (1+l*c),neg_le_abs (l*c)]
    have j := mul_le_mul_of_nonneg_right g p.le
    have m := mul_le_mul_of_nonneg_left d (show 0 ≤ a from abs_nonneg _)
    rw [abs_mul,abs_of_nonneg h] at j
    linarith
  have y : |l| * (η+c*δ/16) < (a+b)/2 := by linarith
  refine (mul_lt_mul_of_pos_right y (p.trans_le u)).trans_le ?_
  have z : (a+b)/2 * (a+b) ≤ a^2+b^2 := by nlinarith [sq_nonneg (a-b)]
  simpa only [a,b,sq_abs] using z

theorem pair_separates {δ η c l : ℝ} {f r : Covec E} (ne : f ≠ 0)
    (p : 0 < δ) (d : δ ≤ 1) (h : 0 ≤ c) (u : 0 ≤ η)
    (e : |l| * η ≤ δ/16) (err : ‖r-c • bend δ f‖ ≤ (η+c*δ/16)*‖f‖) :
    ¬∀ x, f x + l * r x = 0 := by
  intro k
  apply (pair_arithmetic p d h e).not_ge
  apply rotated_lower f ne (by positivity)
  intro x
  have y := ((r-c • bend δ f).le_opNorm x).trans (mul_le_mul_of_nonneg_right err (norm_nonneg _))
  rw [Real.norm_eq_abs] at y
  change |r x-c*(f x-δ*f (I • x))| ≤ _ at y
  rw [show (1+l*c)*f x-l*c*δ*f (I • x) = -l*(r x-c*(f x - δ*f (I • x))) by linarith [k x],
    abs_mul,abs_neg]
  exact (mul_le_mul_of_nonneg_left y (abs_nonneg l)).trans_eq (by ring)

end Tilt
end SphereIntegrality
end
