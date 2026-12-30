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

public import LeanK6.Algebra.Splittings.Dominance
public import LeanK6.Algebra.Splittings.CutBases

public section

/-!
# Decomposing an arbitrary action over a split algebra

The rectangular matrices built from all the cuts are inverse
intertwiners. The multiplicity of a simple equals the dimension
of its Hom space, so no choice of bases affects the multiplicities.
-/

noncomputable section
namespace LeanK6.TraceBounds.Center
open LeanK6.GroundField LeanK6.LocalBridge LeanK6.Power.Half Matrix

variable {K : Type*} [Field K] {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    {V : Type*} [Fintype V] [DecidableEq V] (R : Action (matrixTable d) K V)
    (D : ∀ i, Cut (R.pieces.E i))

theorem enter_mem :
    enter R D ∈ arrows (actionOnBlocks K d (mult R D)) R := by
  intro h
  change enter R D * rho K (mult R D) h = R.mat h * enter R D
  rw [← sandwich R D, ← Matrix.mul_assoc, ← Matrix.mul_assoc, enter_leave, Matrix.one_mul]

theorem leave_mem :
    leave R D ∈ arrows R (actionOnBlocks K d (mult R D)) := by
  intro h
  change leave R D * R.mat h = rho K (mult R D) h * leave R D
  rw [← sandwich R D, Matrix.mul_assoc _ (enter R D), enter_leave, Matrix.mul_one]

/-- An arbitrary action is isomorphic to the sum of the simple actions. -/
theorem action_decomposition :
    ∃ (m : Fin n → ℕ) (p : arrows R (actionOnBlocks K d m))
      (j : arrows (actionOnBlocks K d m) R), j.val * p.val = 1 ∧ p.val * j.val = 1 := by
  let E := fun i => cut _ (R.pieces.idem i)
  exact ⟨mult R E, ⟨leave R E, leave_mem R E⟩, ⟨enter R E, enter_mem R E⟩,
    enter_leave R E, leave_enter R E⟩

theorem mult_eq_columns (i : Fin n) :
    mult R D i = Module.finrank K (Split.Columns R i) := by
  rw [(Split.colEquiv R D i).finrank_eq, Module.finrank_pi, Fintype.card_fin, mult]

theorem mult_eq_rows (i : Fin n) :
    mult R D i = Module.finrank K (Split.Rows R i) := by
  rw [(Split.rowEquiv R D i).finrank_eq, Module.finrank_pi, Fintype.card_fin, mult]

theorem mult_independent (E : ∀ i, Cut (R.pieces.E i)) :
    mult R D = mult R E := by
  funext i
  rw [mult_eq_columns, mult_eq_columns]

theorem mult_pos_iff (i : Fin n) :
    0 < mult R D i ↔ R.mat ⟨i,0,0⟩ ≠ 0 := by
  refine ⟨?_, pos R D i⟩
  intro h hzero
  change R.pieces.E i = 0 at hzero
  have hcontract := (congrArg (fun M => (D i).p * M * (D i).i) hzero).symm.trans
    (D i).contract
  rw [Matrix.mul_zero, Matrix.zero_mul] at hcontract
  let j : Fin (D i).rank := ⟨0,h⟩
  exact (zero_ne_one : (0 : K) ≠ 1) (by simpa using congrArg (fun M => M j j) hcontract)

@[expose] def coordinatesEquiv : (Coord d (mult R D) → K) ≃ₗ[K] (V → K) where
  toLinearMap := (enter R D).mulVecLin
  invFun := (leave R D).mulVecLin
  left_inv v := by
    change leave R D *ᵥ (enter R D *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, leave_enter, Matrix.one_mulVec]
  right_inv v := by
    change enter R D *ᵥ (leave R D *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, enter_leave, Matrix.one_mulVec]

theorem dimension_eq_sum :
    Fintype.card V = ∑ i, d i * mult R D i := by
  have h := (coordinatesEquiv R D).finrank_eq.symm
  rw [Module.finrank_pi, Module.finrank_pi] at h
  rw [h]
  simp [Coord, TracePairing.Carrier, SimpleCoord, Fintype.card_sigma, Fintype.sum_sigma]

end LeanK6.TraceBounds.Center
