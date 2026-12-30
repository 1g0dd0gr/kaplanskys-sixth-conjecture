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
public import LeanK6.Divisibility.DiagonalAction.ActionBending
public import LeanK6.TensorNorms.Filtrations.Rebuild

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.DiagonalAction
open CategoryTheory MonoidalCategory Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.External LeanK6.TraceBounds.Plank
open LeanK6.Statements.Fusion LeanK6.IntegralTensors.RegularMeridian LeanK6.RegularTrace
open scoped Kronecker TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

variable {K H E : Type} [Field K] [Ring H] [HopfAlgebra K H] [Ring E] [HopfAlgebra K E]
local notation "𝓒" => RepCat K H
open LeanK6.TraceBounds.Diagonal
open LeanK6.TraceBounds.Plank.SurfaceSummands
variable {n : ℕ} {d : Fin n → ℕ} (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
  (be : Basis (BlockIx d × BlockIx d) K E) (hbe : Fits be (times (matrixTable d) (matrixTable d)))
  (he : read be = grid (read b) (cop (read b))) [hd : ∀ i, NeZero (d i)]

open ProductCenter
open scoped Matrix

local notation "L₀" => operator b hb hs be hbe he

open LeanK6.LocalBridge LeanK6.TracePairing

variable {m : Fin n → ℕ}
local notation "V₀" => General.rep b hb (actionOnBlocks K d m)

omit hd in
theorem action_rebuild {V : Type} [Fintype V] [DecidableEq V] (R : H →ₐ[K] Matrix V V K) :
    Block.actionHom b hb (toAct b hb R) = R := by
  have e : (Block.actionHom b hb (toAct b hb R)).toLinearMap = R.toLinearMap := by
    apply b.ext
    intro i
    exact Block.basis_entry b hb (toAct b hb R) i
  exact AlgHom.ext fun a => LinearMap.congr_fun e a

omit hd in
theorem rep_rebuild (U : 𝓒) :
    General.rep b hb (toAct b hb U.ρ) = U := by
  rcases U with ⟨V,R⟩
  change (⟨V,Block.actionHom b hb (toAct b hb R)⟩ : 𝓒) = ⟨V,R⟩
  rw [action_rebuild]

theorem operator_matrix_any (U : 𝓒) :
    RepCat.mat (L₀ U) = Flag.TensorSlots.State.op (orbit (read b) (toAct b hb U.ρ)) := by
  rw [← rep_rebuild b hb U,operator_matrix,General.rep_act]

omit hd in
theorem dualProduct_act :
    toAct b hb (dualProduct V₀).ρ = TraceBounds.Center.word b hb m := by
  change toAct b hb (Rep.pair (dualRep V₀).ρ (V₀).ρ) = _
  rw [toAct_pair,dual_act,General.rep_act]
  rfl

theorem dualProduct_operator :
    RepCat.mat (L₀ (dualProduct V₀)) =
      Flag.TensorSlots.State.op (orbit (read b) (TraceBounds.Center.word b hb m)) := by
  rw [operator_matrix_any,dualProduct_act]

variable (hse : Function.Involutive (HopfAlgebra.antipode K (A := E)))

theorem standard_trace :
    bentTrace b hb hs be hbe he hse V₀ =
      bent (TraceBounds.diagonal m (read b)) := by
  ext ⟨i,j⟩ ⟨s,t⟩
  rw [bentTrace,Matrix.of_apply,partialTrace_mat,dualProduct_operator]
  change Matrix.trace (orbit (read b) (TraceBounds.Center.word b hb m) ((s,i),(j,t))) =
    Matrix.trace (TraceBounds.diagonal m (read b) (s,t) (i,j))
  rw [diagonal_entry,Plank.orbit,TraceBounds.Center.word_eq]

end LeanK6.Divisibility.DiagonalAction
end
