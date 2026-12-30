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

public import LeanK6.LinkInvariants.RibbonTangles.BraidClosure.Dual

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 160000

/-! # The trace coevaluation restricts to the inverse pairing, even in dimension zero. -/
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500
namespace LeanK6.IntegralTensors.RegularMeridian
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField (SplitAlg BlockIx splitBasis)
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.TraceBounds.AntipodeTrace LeanK6.RegularTrace
variable {K J : Type*} [Field K] [Ring J] [HopfAlgebra K J]
variable (T : Crossing K J)
local notation "S" => antipode K (A:=J)
local notation "ε" => counit (R:=K) (A:=J)
open scoped Kronecker Matrix
namespace Rep
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W]
    (P : J →ₐ[K] Matrix X X K) (Q : J →ₐ[K] Matrix Y Y K)
    (R : J →ₐ[K] Matrix Z Z K) (U : J →ₐ[K] Matrix W W K)
variable (L : Integral K J) (hs : Function.Involutive (antipode K (A:=J)))
  {m : ℕ} (β : Basis (Fin m) K (Maps P Q))
variable [Module.Finite K J] {r : ℕ} (γ : Basis (Fin r) K (Maps Q P))

include hs in
theorem switch_fixed : cable Q P L.e * shift K (Equiv.prodComm X Y) =
    shift K (Equiv.prodComm X Y) * (cable P Q L.e)ᵀ := by
  have h := switch P Q hs L.e
  rw [dual_apply,L.antipode_e] at h
  exact h

theorem cogram_gram : cogram P Q L hs β γ * gram P Q β γ = 1 := by
  rw [gram_eq,cogram]
  let C := columns P Q β
  let D := rows P Q L hs β
  let R := columns Q P γ
  let F := rows Q P L hs γ
  let M := shift K (Equiv.prodComm X Y)
  let H := shift K (Equiv.prodComm Y X)
  have h : R * F * M = M * (C * D)ᵀ := by
    dsimp [C,D,R,F,M]
    rw [columns_rows,columns_rows,switch_fixed P Q L hs]
  have hM : M * H = 1 := shift_shift (Equiv.prodComm Y X)
  have hF : F * R = 1 := rows_columns _ _ _ _ _
  change F * M * Dᵀ * (Cᵀ * H * R) = _
  calc
    _ = F * (M * (C * D)ᵀ) * H * R := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [← h,← Matrix.mul_assoc,Matrix.mul_assoc _ M,hM,Matrix.mul_one,
        ← Matrix.mul_assoc,hF,Matrix.one_mul,hF]

end Rep
end LeanK6.IntegralTensors.RegularMeridian
