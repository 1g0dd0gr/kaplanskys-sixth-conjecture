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

public import LeanK6.Moduli.Stacks.Linearization.Action
public import Mathlib.Analysis.Calculus.FDeriv.Star

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanK6.Divisibility.Linearization
open Filter Topology Metric
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type} [Group G]

local instance : CompleteSpace E := FiniteDimensional.completeSpace ℂ E

omit [FiniteDimensional ℂ E] in
theorem Normal.deriv {a : E → E →L[ℂ] E} (h : Normal a) : HasFDerivAt a (0 : E →L[ℝ] E →L[ℂ] E) 0 := by
  obtain ⟨U,u,v⟩ := h.smooth
  exact h.flat ▸ ((v.contDiffAt u).differentiableAt (by simp)).hasFDerivAt

theorem skew_of_preserves {a : E → E →L[ℂ] E} (h : Normal a) {D : E → E →L[ℂ] E}
    {L : E →L[ℂ] E →L[ℂ] E} (hd : HasFDerivAt D L 0)
    (hz : HasFDerivAt (fun z => transform (D z) (a z)) (0 : E →L[ℝ] E →L[ℂ] E) 0)
    (v : E) : D 0 * star (L v) + L v * star (D 0) = 0 := by
  have d := hd.restrictScalars ℝ
  have t := d.mul' (h.deriv.mul' d.star)
  have w := DFunLike.congr_fun (t.unique hz) v
  change D 0 * (a 0 * star (L v) + (0 : E →L[ℂ] E) * star (D 0))
    + L v * (a 0 * star (D 0)) = 0 at w
  rwa [h.one,one_mul,zero_mul,add_zero,one_mul] at w

theorem complex_skew_zero {D : E →L[ℂ] E} {L : E →L[ℂ] E →L[ℂ] E}
    (e : star D * D = 1) (hs : ∀ v, D * star (L v) + L v * star D = 0) :
    L = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have k := hs (Complex.I • v)
  rw [map_smul,star_smul,Complex.star_def,Complex.conj_I,neg_smul,mul_neg,
    mul_smul_comm,smul_mul_assoc] at k
  have h : L v * star D = D * star (L v) :=
    (smul_right_injective _ Complex.I_ne_zero) (neg_add_eq_zero.mp k).symm
  have z := hs v
  rw [← h,← two_smul ℂ] at z
  have w : L v * star D = 0 := (smul_eq_zero.mp z).resolve_left two_ne_zero
  change L v = 0
  calc
    _ = (L v * star D) * D := by rw [mul_assoc,e,mul_one]
    _ = 0 := by rw [w,zero_mul]

namespace Germ

variable (s : Germ G E) {a : E → E →L[ℂ] E}

theorem second (h : Normal a) (k : s.Preserves a) (g : G) :
    HasFDerivAt (fderiv ℂ (s.φ g)) (0 : E →L[ℂ] E →L[ℂ] E) 0 := by
  have d := (((s.hol g).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have w : HasFDerivAt a (0 : E →L[ℝ] E →L[ℂ] E) (s.φ g 0) := by rw [s.fixed]; exact h.deriv
  have u := (w.comp 0 ((s.derivative g).restrictScalars ℝ)).congr_of_eventuallyEq
    (f₁ := fun z => transform (fderiv ℂ (s.φ g) z) (a z)) ((k g).mono fun _ q => q.symm)
  rw [ContinuousLinearMap.zero_comp] at u
  have e : star (s.d g) * s.d g = 1 := by rw [s.star_d h k,s.d_inv_mul]
  rwa [← complex_skew_zero e (skew_of_preserves h d u)]

end Germ

end LeanK6.Divisibility.Linearization
end

