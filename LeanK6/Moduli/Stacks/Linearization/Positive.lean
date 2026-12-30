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
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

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

namespace ClosedHermitianForm
variable {a : E → E →L[ℂ] E} (h : ClosedHermitianForm a)
include h

theorem orthonormal : ∃ L : E ≃L[ℂ] E, transform L (a 0) = 1 := by
  have p : (a 0).IsPositive := by
    refine ⟨h.symm.self_of_nhds,fun x => ?_⟩
    change 0 ≤ (Inner.inner ℂ (a 0 x) x).re
    by_cases hx : x = 0
    · rw [hx,inner_zero_right]
      exact le_rfl
    exact (h.posdef.self_of_nhds x hx).le
  obtain ⟨R,r,_,e⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    p.isSelfAdjoint p.spectrumRestricts
  have t : R.IsInvertible := by
    refine invertible_of_trivial_kernel _ (fun x hx => h.invertible.self_of_nhds.injective ?_)
    rw [map_zero,← e]
    change R (R x) = 0
    rw [hx,map_zero]
  obtain ⟨M,m⟩ := t
  let L := (M.symm : E →L[ℂ] E)
  have u : L * R = 1 := by
    rw [← m]
    exact ContinuousLinearMap.ext fun x => M.symm_apply_apply x
  have v := congrArg star u
  rw [star_mul,r.star_eq,star_one] at v
  refine ⟨M.symm,?_⟩
  change L * (a 0 * star L) = 1
  rw [← e,mul_assoc,v,mul_one,u]

end ClosedHermitianForm

end LeanK6.Divisibility.Linearization
end

