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

public import LeanK6.ColoredSpheres.RibbonOperators.Dual
public import Mathlib.LinearAlgebra.Matrix.Dual

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 680000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

/-!
# The chosen basis identifies the contragredient simple with the dual vector space
-/

open Module
open scoped Matrix
namespace DualWordCoordinates

theorem sameChosenDualBasis_equivFun_symm_eval
    (k ι : Type*) [Field k] [Fintype ι] [DecidableEq ι]
    (u x : ι → k) :
    ((Pi.basisFun k ι).dualBasis.equivFun.symm u) x = u ⬝ᵥ x := by
  rw [Basis.equivFun_symm_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Basis.dualBasis_apply,
    Pi.basisFun_repr, smul_eq_mul, dotProduct]

end DualWordCoordinates

noncomputable section
open Module Coalgebra HopfAlgebra
open scoped Matrix

namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal

universe u v
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
variable {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)

theorem sameChosenCoordinateDual_equiv (i : Fin n) :
    LeanK6.PeriodMaps.InvariantIntegral.Equivariant (dualAct e i) (dualAction k J (simple e i))
      ((Pi.basisFun k (Fin (d i))).dualBasis.equivFun.symm.toLinearMap) := by
  intro g x
  apply LinearMap.ext
  intro y
  let D := (Pi.basisFun k (Fin (d i))).dualBasis.equivFun.symm
  change D (dualAct e i g x) y = D x (simple e i (antipode k g) y)
  rw [DualWordCoordinates.sameChosenDualBasis_equivFun_symm_eval,
    DualWordCoordinates.sameChosenDualBasis_equivFun_symm_eval, dualAct_apply]
  let A := e (antipode k g) i
  change (Aᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y)
  rw [Matrix.mulVec_transpose]
  exact (Matrix.dotProduct_mulVec x A y).symm

end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
