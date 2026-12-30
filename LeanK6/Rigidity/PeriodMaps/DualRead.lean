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

public import LeanK6.Rigidity.PeriodMaps.Adjoint
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Reading an action on an uncut block from its dual

For a loop which acts as a disk braid, the operator on the original
block is read off before passage to the dual. The loop itself may differ
from the braid by marking rotations, which act trivially on the block. -/

noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module

variable {k U V H G B : Type*} [Field k]
  [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [Group H] [Group G] [Group B]

def primal (σ : H →* Module.End k (Dual k U)) : H →* Module.End k U :=
  (evalEquiv k U).symm.conjRingEquiv.toMulEquiv.toMonoidHom.comp (Adjoint.dualAction σ)

theorem primal_apply (σ : H →* Module.End k (Dual k U)) (h : H) (x : U) (φ : Dual k U) :
    φ (primal σ h x) = σ h⁻¹ φ x :=
  Module.apply_evalEquiv_symm_apply k U φ (Adjoint.dualAction σ h (evalEquiv k U x))

theorem dual_primal (σ : H →* Module.End k (Dual k U)) :
    σ = Adjoint.dualAction (primal σ) := by
  apply MonoidHom.ext
  intro h
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro x
  change σ h φ x = φ (primal σ h⁻¹ x)
  rw [primal_apply, inv_inv]

theorem primal_read (σ : H →* Module.End k (Dual k U)) (τ : G →* Module.End k (Dual k V))
    (ρ : B →* Module.End k V) (f : H →* G) (j : B →* G) (a : U ≃ₗ[k] V)
    (flat : ∀ h y, a.toLinearMap.dualMap (τ (f h) y) = σ h (a.toLinearMap.dualMap y))
    (read : ∀ b, τ (j b) = Adjoint.dualAction ρ b)
    (h : H) (b : B) (path : τ (f h) = τ (j b)) (x : U) :
    a (primal σ h x) = ρ b (a x) := by
  apply (evalEquiv k V).injective
  apply LinearMap.ext
  intro φ
  change a.toLinearMap.dualMap φ (primal σ h x) = φ (ρ b (a x))
  have inv : τ (f h⁻¹) = τ (j b⁻¹) := by
    apply left_inv_eq_right_inv (a := τ (f h))
    · rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
    · rw [path, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  rw [primal_apply, ← flat, inv, read]
  change φ (ρ (b⁻¹)⁻¹ (a x)) = φ (ρ b (a x))
  rw [inv_inv]

end LeanK6.PeriodMaps.Family
end
