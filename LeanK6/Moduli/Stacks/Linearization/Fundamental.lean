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

public import LeanK6.Moduli.Stacks.Linearization.Covariant
public import Mathlib.Analysis.Calculus.FDeriv.Star

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Linearization
open Filter Topology Metric
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type} [Group G]

local instance : CompleteSpace E := FiniteDimensional.completeSpace ℂ E

omit [FiniteDimensional ℂ E] in
theorem fundamental_deriv {g : E → E →L[ℂ] E} {D : E →L[ℝ] E →L[ℂ] E} {z : E}
    (h : HasFDerivAt g D z) (v w u : E) :
    fderiv ℝ (fun y => fundamental g y w u) z v = (Inner.inner ℂ (D v w) u).im := by
  let e := ((innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ E w)).restrictScalars ℝ
  let a := Complex.imCLM.comp (Complex.conjCLE.toContinuousLinearMap.comp e)
  have t (A : E →L[ℂ] E) : a A = (Inner.inner ℂ (A w) u).im :=
    congrArg Complex.im (inner_conj_symm _ _)
  have q : (fun y => fundamental g y w u) = a ∘ g :=
    funext fun y => (t (g y)).symm
  rw [q,(a.hasFDerivAt.comp z h).fderiv,ContinuousLinearMap.comp_apply,t]

omit [FiniteDimensional ℂ E] in
theorem ext_inner_im {v w : E}
    (h : ∀ z, (Inner.inner ℂ v z).im = (Inner.inner ℂ w z).im) : v = w := by
  refine ext_inner_right ℂ fun z => Complex.ext ?_ (h z)
  have t := h (Complex.I • z)
  rwa [inner_smul_right,inner_smul_right,Complex.I_mul_im,Complex.I_mul_im] at t

omit [FiniteDimensional ℂ E] in
theorem inner_i_i (A : E →L[ℂ] E) (v w : E) :
    Inner.inner ℂ (A (Complex.I • v)) (Complex.I • w) = Inner.inner ℂ (A v) w := by
  rw [map_smul,inner_smul_left,inner_smul_right,← mul_assoc,Complex.conj_I,neg_mul,
    Complex.I_mul_I,neg_neg,one_mul]

namespace ClosedHermitianMetric
variable {g : E → E →L[ℂ] E} (h : ClosedHermitianMetric g)
include h

theorem deriv_symm (v w u : E) :
    Inner.inner ℂ (fderiv ℝ g 0 v w) u = Inner.inner ℂ w (fderiv ℝ g 0 v u) := by
  have he : (fun x => star (g x)) =ᶠ[𝓝 0] g :=
    h.symm.mono fun _ r => (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr r).star_eq
  have e : star (fderiv ℝ g 0 v) = fderiv ℝ g 0 v :=
    DFunLike.congr_fun (h.deriv.star.unique (h.deriv.congr_of_eventuallyEq he)) v
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp e w u

omit [FiniteDimensional ℂ E] in
theorem cyclic (v w u : E) :
    (Inner.inner ℂ (fderiv ℝ g 0 v w) u).im +
    (Inner.inner ℂ (fderiv ℝ g 0 w u) v).im +
    (Inner.inner ℂ (fderiv ℝ g 0 u v) w).im = 0 := by
  have t := h.closed v w u
  rwa [dOmega,fundamental_deriv h.deriv,fundamental_deriv h.deriv,fundamental_deriv h.deriv] at t

theorem cyclic_alt (v w u : E) :
    (Inner.inner ℂ (fderiv ℝ g 0 v w) u).im -
    (Inner.inner ℂ (fderiv ℝ g 0 w v) u).im +
    (Inner.inner ℂ (fderiv ℝ g 0 u v) w).im = 0 := by
  have t := h.cyclic v w u
  rw [h.deriv_symm w u v,← inner_conj_symm u (fderiv ℝ g 0 w v),Complex.conj_im,← sub_eq_add_neg]
    at t
  exact t

theorem holPart_symm (v w : E) :
    holPart (fderiv ℝ g 0) v w = holPart (fderiv ℝ g 0) w v := by
  change (2 : ℂ)⁻¹ • (fderiv ℝ g 0 v w - Complex.I • fderiv ℝ g 0 (Complex.I • v) w) =
    (2 : ℂ)⁻¹ • (fderiv ℝ g 0 w v - Complex.I • fderiv ℝ g 0 (Complex.I • w) v)
  refine congrArg ((2 : ℂ)⁻¹ • ·) (ext_inner_im fun u => ?_)
  have t := h.cyclic_alt (Complex.I • v) (Complex.I • w) u
  rw [inner_i_i,map_smul (fderiv ℝ g 0 (Complex.I • v)),map_smul (fderiv ℝ g 0 (Complex.I • w)),
    inner_smul_left,inner_smul_left,Complex.conj_I,neg_mul,
    neg_mul,Complex.neg_im,Complex.neg_im,Complex.I_mul_im,Complex.I_mul_im,neg_sub_neg] at t
  have e := sub_eq_sub_iff_add_eq_add.mp (add_right_cancel ((h.cyclic_alt v w u).trans t.symm))
  rw [inner_sub_left,inner_sub_left,inner_smul_left,inner_smul_left,Complex.conj_I,
    neg_mul,neg_mul,Complex.sub_im,Complex.sub_im,Complex.neg_im,Complex.neg_im,
    Complex.I_mul_im,Complex.I_mul_im,sub_neg_eq_add,sub_neg_eq_add]
  exact e.trans (add_comm ..)

theorem inverse : ClosedHermitianForm (fun z => (g z).inverse) := by
  refine ⟨h.inverse_smooth,h.inverse_symm,h.inverse_posdef,?_⟩
  have e : covariant (fun z => (g z).inverse) =ᶠ[𝓝 0] g :=
    h.invertible.mono fun _ t => t.inverse_inverse
  rw [e.fderiv_eq (𝕜 := ℝ)]
  exact h.holPart_symm

end ClosedHermitianMetric

end LeanK6.Divisibility.Linearization
end

