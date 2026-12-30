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

public import LeanK6.Moduli.Stacks.Linearization.Invertible
public import LeanK6.Moduli.Stacks.Linearization.Jet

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

namespace ClosedHermitianForm
variable {a : E → E →L[ℂ] E} (h : ClosedHermitianForm a)
include h

def beta (h : ClosedHermitianForm a) : E →L[ℂ] E →L[ℂ] E :=
  let b : E →ₗ[ℂ] E →L[ℂ] E := {
    toFun := holPart (fderiv ℝ (covariant a) 0)
    map_add' := by
      intro x y
      refine ContinuousLinearMap.ext fun w => ?_
      change _ = holPart (fderiv ℝ (covariant a) 0) x w + holPart (fderiv ℝ (covariant a) 0) y w
      rw [h.closed (x+y) w,h.closed x w,h.closed y w,map_add]
    map_smul' := by
      intro r x
      refine ContinuousLinearMap.ext fun w => ?_
      change _ = r • holPart (fderiv ℝ (covariant a) 0) x w
      rw [h.closed (r • x) w,h.closed x w,map_smul] }
  b.toContinuousLinearMap

theorem beta_symm (x y : E) : h.beta x y = h.beta y x := h.closed x y

theorem covariant_deriv_self_adjoint (v : E) :
    star (fderiv ℝ (covariant a) 0 v) = fderiv ℝ (covariant a) 0 v := by
  have e : (fun z => star (covariant a z)) =ᶠ[𝓝 0] covariant a := h.covariant_self_adjoint
  have d := h.covariant_deriv
  exact DFunLike.congr_fun (d.star.unique (d.congr_of_eventuallyEq e)) v

theorem beta_add_star (v : E) :
    h.beta v + star (h.beta v) = fderiv ℝ (covariant a) 0 v := by
  change holPart (fderiv ℝ (covariant a) 0) v + star (holPart (fderiv ℝ (covariant a) 0) v) = _
  rw [holPart,star_smul,star_inv₀,star_ofNat,star_sub,star_smul,
    h.covariant_deriv_self_adjoint,h.covariant_deriv_self_adjoint,
    Complex.star_def,Complex.conj_I,neg_smul,sub_neg_eq_add,← smul_add,
    sub_add_add_cancel,← two_smul ℂ,inv_smul_smul₀ two_ne_zero]

theorem metric_deriv (v : E) :
    a 0 * fderiv ℝ (covariant a) 0 v * a 0 + fderiv ℝ a 0 v = 0 := by
  have e : (fun z => a z * covariant a z) =ᶠ[𝓝 0] fun _ => 1 := h.mul_covariant
  have d := (h.deriv.mul' h.covariant_deriv).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (1 : E →L[ℂ] E) (0 : E)).congr_of_eventuallyEq e)
  have t := DFunLike.congr_fun d v
  change a 0 * fderiv ℝ (covariant a) 0 v + fderiv ℝ a 0 v * covariant a 0 = 0 at t
  have w := congrArg (fun u => u * a 0) t
  rwa [add_mul,mul_assoc (fderiv ℝ a 0 v),h.covariant_mul.self_of_nhds,mul_one,zero_mul] at w

def connection (h : ClosedHermitianForm a) : E →L[ℂ] E →L[ℂ] E :=
  (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (a 0)).comp h.beta

theorem connection_symm (v w : E) : h.connection v w = h.connection w v :=
  congrArg (a 0) (h.beta_symm v w)

theorem connection_identity (v : E) :
    a 0 * star (h.connection v) + fderiv ℝ a 0 v + h.connection v * a 0 = 0 := by
  change a 0 * star (a 0 * h.beta v) + fderiv ℝ a 0 v + a 0 * h.beta v * a 0 = 0
  rw [star_mul,h.self_adjoint.self_of_nhds,← mul_assoc,add_comm _ (a 0 * h.beta v * a 0),
    ← add_assoc,← add_mul,← mul_add,h.beta_add_star,h.metric_deriv]

end ClosedHermitianForm

end LeanK6.Divisibility.Linearization
end

