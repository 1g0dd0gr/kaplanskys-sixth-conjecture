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

public import LeanK6.ColoredSpheres.RibbonOperators.Hexagon

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The positive adjacent braids and exact Yang–Baxter including a passive tail -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace Crossing
variable (T : Crossing k J)
local notation "S" => antipode k (A:=J)
open LeanK6.TraceBounds.Diagonal LeanK6.PeriodMaps.InvariantIntegral
variable {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] (a : J →ₐ[k] Module.End k X)
  (b : J →ₐ[k] Module.End k Y) (c : J →ₐ[k] Module.End k Z)

def adjacent (W : Type*) [AddCommGroup W] [Module k W] :
    X ⊗[k] (Y ⊗[k] W) ≃ₗ[k] Y ⊗[k] (X ⊗[k] W) :=
  ((TensorProduct.assoc k X Y W).symm.trans ((T.block a b).rTensor W)).trans
    (TensorProduct.assoc k Y X W)

variable {W : Type*} [AddCommGroup W] [Module k W]

theorem adjacent_tmul (x : X) (y : Y) (w : W) :
    T.adjacent a b W (x ⊗ₜ[k] (y ⊗ₜ[k] w)) =
      ∑ i, b (T.r i) y ⊗ₜ[k] (a (T.l i) x ⊗ₜ[k] w) := by
  simp only [adjacent,LinearEquiv.trans_apply,TensorProduct.assoc_symm_tmul,
    LinearEquiv.rTensor_tmul,block_tmul,TensorProduct.sum_tmul,map_sum,TensorProduct.assoc_tmul]

theorem adjacent_equiv : Equivariant (pair a (pair b c)) (pair b (pair a c))
    (T.adjacent a b Z).toLinearMap := by
  intro h u
  let α := TensorProduct.assoc k X Y Z
  let β := TensorProduct.assoc k Y X Z
  let F := (T.block a b).toLinearMap.rTensor Z
  have e₁ := equiv_symm _ _ α (reassoc a b c) h u
  have e₂ := lift_left _ _ c _ (T.block_equivariant a b) h (α.symm u)
  exact (congrArg (fun z => β (F z)) e₁).trans
    ((congrArg β e₂).trans (reassoc b a c h (F (α.symm u))))

theorem adjacent_tail {V : Type*} [AddCommGroup V] [Module k V] (f : W →ₗ[k] V)
    (u : X ⊗[k] (Y ⊗[k] W)) :
    T.adjacent a b V ((f.lTensor Y).lTensor X u) =
    (f.lTensor X).lTensor Y (T.adjacent a b W u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x v =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [TensorProduct.tmul_add,map_add,hy,hz]
    | tmul y w => simp only [LinearMap.lTensor_tmul,adjacent_tmul,map_sum]

/-- Reorder the two entries of a diagonal block before and after it
    crosses a third entry. The two ways give equal operators. -/
theorem ybe3 (x : X) (y : Y) (z : Z) :
    (∑ i, ∑ j, ∑ l, c (T.r l) (c (T.r j) z) ⊗ₜ[k]
      (b (T.l l) (b (T.r i) y) ⊗ₜ[k] a (T.l j) (a (T.l i) x))) =
     ∑ i, ∑ j, ∑ l, c (T.r j) (c (T.r i) z) ⊗ₜ[k]
      (b (T.r l) (b (T.l i) y) ⊗ₜ[k] a (T.l l) (a (T.l j) x)) := by
  have h := T.natural (pair a b) (pair b a) c c (T.block a b).toLinearMap LinearMap.id
    (T.block_equivariant a b) (fun _ _ => rfl) ((x ⊗ₜ[k] y) ⊗ₜ[k] z)
  simp only [TensorProduct.map_tmul,LinearMap.id_apply,LinearEquiv.coe_toLinearMap] at h
  rw [T.block_tmul a b,T.block_pair_left a b c] at h
  simp only [TensorProduct.sum_tmul,map_sum,block_pair_left,TensorProduct.map_tmul,
    LinearMap.id_apply,LinearEquiv.coe_toLinearMap,T.block_tmul a b,TensorProduct.tmul_sum] at h
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact h

theorem ybe (u : X ⊗[k] (Y ⊗[k] (Z ⊗[k] W))) :
    T.adjacent b c (X ⊗[k] W) ((T.adjacent a c W).lTensor Y (T.adjacent a b (Z ⊗[k] W) u)) =
      (T.adjacent a b W).lTensor Z
        (T.adjacent a c (Y ⊗[k] W) ((T.adjacent b c W).lTensor X u)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x v =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [TensorProduct.tmul_add,map_add,hy,hz]
    | tmul y v =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add z w hz hw => simp only [TensorProduct.tmul_add,map_add,hz,hw]
      | tmul z w =>
        have h := congrArg (fun t =>
          (TensorProduct.assoc k Y X W).lTensor Z (TensorProduct.assoc k Z (Y ⊗[k] X) W
            (t ⊗ₜ[k] w))) (T.ybe3 a b c x y z)
        simp only [adjacent_tmul,LinearEquiv.lTensor_tmul,map_sum,TensorProduct.tmul_sum]
        simpa only [TensorProduct.sum_tmul,map_sum,TensorProduct.assoc_tmul,
          LinearEquiv.lTensor_tmul] using h

end Crossing

end LeanK6.ColoredSpheres.Braid

