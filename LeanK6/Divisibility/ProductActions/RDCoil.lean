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
public import LeanK6.Algebra.Antipode.Equivariance
public import LeanK6.TensorNorms.Filtrations.Dual
public import LeanK6.TensorNorms.Filtrations.Rebuild

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Matrix-coordinate coproduct sums for each of the two diagonal variables. -/
noncomputable section
namespace LeanK6.TraceBounds.Plank
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.TraceBounds.External LeanK6.TraceBounds.Diagonal
open LeanK6.LocalBridge LeanK6.TraceBounds.Center
open scoped TensorProduct Kronecker Matrix
set_option maxHeartbeats 410000
set_option maxRecDepth 4900
variable {K H ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra K H] (b : Basis ι K H) (hb : Fits b t)
  {V : Type} [Fintype V] [DecidableEq V] (U : Action t K V)

variable {D : Type} [AddCommGroup D] [Module K D] (ρ : H →ₐ[K] Module.End K D)

omit [DecidableEq ι] in
theorem cop_eval (h : ι) :
    Coalgebra.comul (R:=K) (b h) =
      ∑ a, ∑ c, comul (read b) h a c • (b a ⊗ₜ[K] b c) := by
  have q := (b.tensorProduct b).sum_repr (Coalgebra.comul (R:=K) (b h))
  rw [Fintype.sum_prod_type] at q
  simp only [Basis.tensorProduct_apply] at q
  exact q.symm

omit [DecidableEq ι] in
theorem atLeft (η : Dual K D) (l : Dual K H) (v : D) (h : ι) :
    fstAction ρ (b h) (pureTensor η l v) =
      ∑ a, ∑ c, comul (read b) h a c •
        pureTensor (dualAction K H ρ (b a) η) (leftAction K H (b c) l) v := by
  change ((pairAction (dualAction K H ρ) (leftAction K H)
    (Coalgebra.comul (R:=K) (b h))).rTensor D) ((η ⊗ₜ[K] l) ⊗ₜ[K] v) = _
  rw [LinearMap.rTensor_tmul,cop_eval]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,pairAction_tmul,
    TensorProduct.sum_tmul,TensorProduct.smul_tmul',pureTensor]

omit [DecidableEq ι] in
theorem atRight (η : Dual K D) (l : Dual K H) (v : D) (h : ι) :
    sndAction ρ (b h) (pureTensor η l v) =
      ∑ a, ∑ c, comul (read b) h a c •
        pureTensor η (rightAction K H (b a) l) (ρ (b c) v) := by
  change pairAction (onSecond (Dual K D) (rightAction K H)) ρ
    (Coalgebra.comul (R:=K) (b h)) ((η ⊗ₜ[K] l) ⊗ₜ[K] v) = _
  rw [cop_eval]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,pairAction_tmul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  change _ • ((((rightAction K H (b a)).lTensor (Dual K D)) (η ⊗ₜ[K] l))
    ⊗ₜ[K] _) = _
  rw [LinearMap.lTensor_tmul]
  rfl

omit [DecidableEq ι] in
theorem swellLeft (η : Dual K D) (v : D) (h : ι) :
    leftAction K H (b h) * kernel ρ η v =
      ∑ a, ∑ c, comul (read b) h a c •
        (kernel ρ (dualAction K H ρ (b a) η) v * leftAction K H (b c)) := by
  apply LinearMap.ext
  intro l
  apply LinearMap.ext
  intro u
  have z := (diagonalMap_equivariant ρ).1 (b h) (pureTensor η l v) u
  simp only [atLeft,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply] at z
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,mul_apply_eq_comp,kernel_apply]
  exact z.symm

omit [DecidableEq ι] in
theorem swellRight (η : Dual K D) (v : D) (h : ι) :
    rightAction K H (b h) * kernel ρ η v =
      ∑ a, ∑ c, comul (read b) h a c •
        (kernel ρ η (ρ (b c) v) * rightAction K H (b a)) := by
  apply LinearMap.ext
  intro l
  apply LinearMap.ext
  intro u
  have z := (diagonalMap_equivariant ρ).2 (b h) (pureTensor η l v) u
  simp only [atRight,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply] at z
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,mul_apply_eq_comp,kernel_apply]
  exact z.symm

end LeanK6.TraceBounds.Plank
