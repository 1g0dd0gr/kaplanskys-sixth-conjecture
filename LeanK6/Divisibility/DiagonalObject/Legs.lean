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

public import LeanK6.Divisibility.TensorProducts.Table

public section

/-! # The two exterior legs on a tensor product -/

noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half
open scoped Kronecker

variable {K ι V W : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] {t : Table ι} {x : Slot ι → K}
  {U : Action (times t t) K V} {Z : Action (times t t) K W}
  {y : Slot (ι × ι) → K}

theorem tensorLeg (hx : Valid t x) (hy : Valid (times t t) y) (he : y = grid x (cop x))
    (A : ι → Matrix V V K) (C : ι → Matrix W W K)
    (hU : ∀ u v, U.mat (u,v) = counit x v • A u)
    (hZ : ∀ u v, Z.mat (u,v) = counit x u • C v)
    (u v : ι) :
    (U.tensor hy Z).mat (u,v) = A u ⊗ₖ C v := by
  subst y
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Action.tensor,combine_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Fintype.sum_prod_type,comul,grid,cop,hU,hZ,Matrix.kronecker_apply]
  have calcRow (u₁ : ι) :
      (∑ v₁, ∑ u₂, ∑ v₂,
        (comul x u u₁ u₂ * comul x v v₂ v₁) *
          ((counit x v₁ * A u₁ i k) * (counit x u₂ * C v₂ j l))) =
        (∑ u₂, comul x u u₁ u₂ * counit x u₂) * A u₁ i k *
        (∑ v₂, (∑ v₁, comul x v v₂ v₁ * counit x v₁) * C v₂ j l) := by
    conv_lhs => enter [2,a]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    ring
  change (∑ u₁, ∑ v₁, ∑ u₂, ∑ v₂,
      (comul x u u₁ u₂ * comul x v v₂ v₁) *
        ((counit x v₁ * A u₁ i k) * (counit x u₂ * C v₂ j l))) = _
  simp_rw [calcRow, hx.2.2.2.2.2.2.1]
  simp [Nat.cast_ite,ite_mul]

end LeanK6.TraceBounds.External
