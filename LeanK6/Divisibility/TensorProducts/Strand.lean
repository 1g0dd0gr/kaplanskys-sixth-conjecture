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

public import LeanK6.Divisibility.TensorProducts.Cop
public import LeanK6.Algebra.Double.Pairs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Passing a Yetter–Drinfeld pair to the reversed comultiplication

If J denotes the coaction matrix in H ⊗ B, the Yetter–Drinfeld relation
reads J Δᵒᵖ_R = Δ_R J. Its inverse has first leg transformed by S,
and satisfies the relation with the two coproducts interchanged.
-/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open scoped TensorProduct
set_option maxHeartbeats 800000
variable {K H ι B : Type*} [Field K] [Ring H] [HopfAlgebra K H]
  [Fintype ι] {t : Table ι} [Ring B] [Algebra K B]
  (b : Basis ι K H) (hb : Fits b t)

def strand (A : ι → B) : H ⊗[K] B := ∑ g, b g ⊗ₜ[K] A g

def flipA (x : Slot ι → K) (A : ι → B) (i : ι) : B := ∑ g, antipode x g i • A g

def slice (r : ι) : H ⊗[K] B →ₗ[K] B :=
  (TensorProduct.lid K B).toLinearMap.comp ((b.coord r).rTensor B)

omit [Fintype ι] in
theorem slice_apply (r : ι) (h : H) (z : B) :
    slice b r (h ⊗ₜ[K] z) = b.coord r h • z := by
  simp only [slice,LinearMap.comp_apply,LinearMap.rTensor_tmul,LinearEquiv.coe_toLinearMap,
    TensorProduct.lid_tmul]

theorem total (z : H ⊗[K] B) : ∑ i, b i ⊗ₜ[K] slice b i z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul h y =>
    simp only [slice_apply,TensorProduct.tmul_smul,TensorProduct.smul_tmul',
      ← TensorProduct.sum_tmul,Basis.coord_apply,Basis.sum_repr]
  | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,Finset.sum_add_distrib,hx,hy]

theorem slice_ext {z w : H ⊗[K] B} (h : ∀ i, slice b i z = slice b i w) : z = w := by
  rw [← total b z, ← total b w]
  simp only [h]

theorem strand_flip (A : ι → B) :
    strand b (flipA (read b) A) =
      ∑ g, HopfAlgebra.antipode K (b g) ⊗ₜ[K] A g := by
  simp only [strand,flipA,TensorProduct.tmul_sum,TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← TensorProduct.sum_tmul]
  exact congrArg (fun z : H => z ⊗ₜ[K] A i) (b.sum_repr (HopfAlgebra.antipode K (b i)))

variable (P : Pair t (read b) B) (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
local notation "S" => HopfAlgebra.antipode K (A := H)

include hs in
theorem undo_left :
    strand b (flipA (read b) P.A) * strand b P.A = 1 := by
  rw [strand_flip,strand,Finset.sum_mul]
  simp only [Finset.mul_sum,Algebra.TensorProduct.tmul_mul_tmul,P.co,
    TensorProduct.tmul_sum,TensorProduct.tmul_smul]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2,k]; rw [Finset.sum_comm]
  rw [Algebra.TensorProduct.one_def]
  conv_rhs => rhs; rw [← P.counital]
  simp only [TensorProduct.tmul_sum,TensorProduct.tmul_smul,TensorProduct.smul_tmul',
    ← TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrArg S (HopfAlgebra.sum_antipode_mul_eq_smul (expansion b (b i)))
  simp only [map_sum,RegularTrace.antipode_product K,hs _,map_smul,
    HopfAlgebra.antipode_one] at h
  simp only [expansion,Fintype.sum_prod_type,mul_smul_comm] at h
  exact congrArg (fun z : H => z ⊗ₜ[K] P.A i) h
include hs in
theorem undo_right :
    strand b P.A * strand b (flipA (read b) P.A) = 1 := by
  rw [strand_flip,strand,Finset.sum_mul]
  simp only [Finset.mul_sum,Algebra.TensorProduct.tmul_mul_tmul,P.co,
    TensorProduct.tmul_sum,TensorProduct.tmul_smul]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2,k]; rw [Finset.sum_comm]
  rw [Algebra.TensorProduct.one_def]
  conv_rhs => rhs; rw [← P.counital]
  simp only [TensorProduct.tmul_sum,TensorProduct.tmul_smul,TensorProduct.smul_tmul',
    ← TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Coregular.reverse hs (expansion b (b i))
  simp only [expansion,Fintype.sum_prod_type,map_smul,mul_smul_comm] at h
  exact congrArg (fun z : H => z ⊗ₜ[K] P.A i) h

end LeanK6.TraceBounds.External
