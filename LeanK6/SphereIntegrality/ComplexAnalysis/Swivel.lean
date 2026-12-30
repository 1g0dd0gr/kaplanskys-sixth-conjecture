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
public import LeanK6.SphereIntegrality.ComplexAnalysis.Sweep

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
open Set Metric Complex
open scoped Classical
namespace ComplexAnalysis

structure Axes where
  u : ℂ
  unit : ‖u‖ = 1

namespace Axes
variable (R : Axes)

def X (t : ℂ) := (R.u*t).re
def Y (t : ℂ) := (R.u*t).im
def atXY (a b : ℝ) := ((a:ℂ) + (b:ℂ)*I)/R.u

theorem ne : R.u ≠ 0 := norm_ne_zero_iff.mp (by rw [R.unit]; exact one_ne_zero)
theorem mul_atXY (a b : ℝ) : R.u * R.atXY a b = a+(b:ℂ)*I := mul_div_cancel₀ _ R.ne
theorem ab (t : ℂ) : R.atXY (R.X t) (R.Y t) = t := by
  rw [atXY,X,Y,re_add_im, mul_div_cancel_left₀ _ R.ne]
@[simp] theorem X_at (a b : ℝ) : R.X (R.atXY a b) = a := by simp [X,R.mul_atXY]
@[simp] theorem Y_at (a b : ℝ) : R.Y (R.atXY a b) = b := by simp [Y,R.mul_atXY]
@[simp] theorem origin : R.atXY 0 0 = 0 := by simp [atXY]

theorem xb (t : ℂ) : |R.X t| ≤ ‖t‖ :=
  (abs_re_le_norm _).trans (by rw [norm_mul,R.unit,one_mul])

theorem yb (t : ℂ) : |R.Y t| ≤ ‖t‖ :=
  (abs_im_le_norm _).trans (by rw [norm_mul,R.unit,one_mul])

theorem lower (a b : ℝ) : |b| ≤ ‖R.atXY a b‖ := by simpa using R.yb (R.atXY a b)
theorem upper (a b : ℝ) : ‖R.atXY a b‖ ≤ |a| + |b| := by
  have d := norm_le_abs_re_add_abs_im (R.u * R.atXY a b)
  rw [norm_mul,R.unit,one_mul] at d
  change ‖R.atXY a b‖ ≤ |R.X _|+|R.Y _| at d
  simpa using d

theorem norm_sq (a b : ℝ) : ‖R.atXY a b‖^2 = a*a + b*b := by
  have d := Complex.sq_norm (R.u * R.atXY a b)
  rw [Complex.normSq_apply,norm_mul,R.unit,one_mul] at d
  change ‖R.atXY a b‖^2 = R.X _ * R.X _ + R.Y _ * R.Y _ at d
  simpa using d

theorem mono {b c : ℝ} (a : ℝ) (h : |b| ≤ |c|) : ‖R.atXY a b‖ ≤ ‖R.atXY a c‖ := by
  have e := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,sq_abs] at e
  nlinarith [R.norm_sq a b,R.norm_sq a c,norm_nonneg (R.atXY a c)]

theorem sub (a b c : ℝ) : ‖R.atXY a b - R.atXY a c‖ = |b-c| := by
  rw [atXY,atXY,← sub_div,add_sub_add_left_eq_sub,← sub_mul,← ofReal_sub,
    norm_div,norm_mul,R.unit,norm_I,mul_one,div_one,norm_real,Real.norm_eq_abs]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def mark (x : E) (a b : ℝ) := (x,R.atXY a b)

omit [NormedSpace ℂ E] in
theorem dist (x : E) (a b c : ℝ) : ‖R.mark x a b - R.mark x a c‖ = |b-c| := by
  simp [mark,Prod.norm_def,R.sub]

theorem seg (x : E) (a b c : ℝ) : segment ℝ (R.mark x a b) (R.mark x a c) =
    R.mark x a '' uIcc b c := by
  rw [← segment_eq_uIcc,segment_eq_image',segment_eq_image',image_image]
  congr 1
  funext v
  apply Prod.ext
  · simp [mark]
  simp only [mark,atXY,Prod.snd_add,Prod.snd_sub,Prod.smul_snd,real_smul,smul_eq_mul,ofReal_add,ofReal_mul,
    ofReal_sub]
  ring

theorem along {x : E} {a b c d : ℝ} (m : b ∈ uIcc c d) :
    R.mark x a b ∈ segment ℝ (R.mark x a c) (R.mark x a d) := by
  rw [R.seg]
  exact ⟨b,m,rfl⟩

def project (b : ℝ) (x : E × ℂ) := R.mark x.1 (R.X x.2) b

omit [NormedSpace ℂ E] in
theorem proj_cont (b : ℝ) : Continuous (R.project b (E := E)) := by
  unfold project mark X atXY
  fun_prop

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
@[simp] theorem proj_mark (b : ℝ) (x : E) (a c : ℝ) :
    R.project b (R.mark x a c) = R.mark x a b := by simp [project,mark]

end Axes
end ComplexAnalysis

end Tilt
end SphereIntegrality
end
