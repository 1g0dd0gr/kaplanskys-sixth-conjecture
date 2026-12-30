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

public import LeanK6.Moduli.Stacks.Linearization.Connection
public import LeanK6.Moduli.Stacks.Linearization.Metric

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

def quadratic (z : E) : E := z + (2 : ℂ)⁻¹ • h.connection z z

theorem quadratic_zero : h.quadratic 0 = 0 := by simp [quadratic]

theorem quadratic_hol : ContDiff ℂ ∞ h.quadratic :=
  contDiff_id.add ((h.connection.contDiff.clm_apply contDiff_id).const_smul (2 : ℂ)⁻¹)

theorem quadratic_deriv (z : E) :
    HasFDerivAt h.quadratic (1 + h.connection z) z := by
  have i := hasFDerivAt_id (𝕜 := ℂ) z
  have u := i.fun_add ((h.connection.hasFDerivAt.clm_apply i).fun_const_smul (2 : ℂ)⁻¹)
  have e : h.connection.flip z = h.connection z :=
    ContinuousLinearMap.ext fun v => h.connection_symm v z
  rw [ContinuousLinearMap.comp_id,id_eq z,e,← two_smul ℂ,inv_smul_smul₀ two_ne_zero] at u
  exact u

theorem quadratic_first : HasFDerivAt h.quadratic (1 : E →L[ℂ] E) 0 := by
  simpa only [map_zero,add_zero] using h.quadratic_deriv 0

theorem quadratic_flat :
    HasFDerivAt (fun z => transform (1 + h.connection z) (a z))
      (0 : E →L[ℝ] E →L[ℂ] E) 0 := by
  have t : HasFDerivAt (fun z => 1 + h.connection z) h.connection 0 :=
    h.connection.hasFDerivAt.const_add _
  have d := t.restrictScalars ℝ
  refine Coordinates.zero_of_pointwise (d.mul' (h.deriv.mul' d.star)) (fun v => ?_)
  change (1 + h.connection 0) * (a 0 * star (h.connection v) +
    fderiv ℝ a 0 v * star (1 + h.connection 0)) +
    h.connection v * (a 0 * star (1 + h.connection 0)) = 0
  rw [map_zero,add_zero,star_one,one_mul,mul_one,mul_one,h.connection_identity]

variable (L : E ≃L[ℂ] E)

def corrected (z : E) := L (h.quadratic z)

theorem corrected_zero : h.corrected L 0 = 0 := by rw [corrected,h.quadratic_zero,map_zero]

theorem corrected_hol : ∀ᶠ z in 𝓝 (0 : E), ContDiffAt ℂ ∞ (h.corrected L) z :=
  Eventually.of_forall fun _ => (L.toContinuousLinearMap.contDiff.comp h.quadratic_hol).contDiffAt

theorem corrected_first : HasFDerivAt (h.corrected L) (L : E →L[ℂ] E) 0 :=
  L.toContinuousLinearMap.hasFDerivAt.comp 0 h.quadratic_first

theorem corrected_flat :
    HasFDerivAt (fun z => transform (fderiv ℂ (h.corrected L) z) (a z))
      (0 : E →L[ℝ] E →L[ℂ] E) 0 := by
  let m := ContinuousLinearMap.mul ℝ (E →L[ℂ] E)
  let b := (m L).comp (m.flip (star (L : E →L[ℂ] E)))
  have t := b.hasFDerivAt.comp 0 h.quadratic_flat
  rw [ContinuousLinearMap.comp_zero] at t
  refine t.congr_of_eventuallyEq (Eventually.of_forall (fun z => ?_))
  have d : HasFDerivAt (h.corrected L) ((L : E →L[ℂ] E).comp (1 + h.connection z)) z :=
    L.toContinuousLinearMap.hasFDerivAt.comp z (h.quadratic_deriv z)
  change transform (fderiv ℂ (h.corrected L) z) (a z) = _
  rw [d.fderiv,transform_comp]
  rfl

end ClosedHermitianForm

end LeanK6.Divisibility.Linearization
end

