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

public import LeanK6.Algebra.Antipode.Positive
public import LeanK6.Algebra.Antipode.Regular
public import LeanK6.ColoredSpheres.RibbonOperators.Cross

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Partial traces of monodromy are central in the involutive case -/
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500
namespace LeanK6.IntegralTensors.RegularMeridian
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField (SplitAlg BlockIx splitBasis)
open LeanK6.RegularTrace LeanK6.ColoredSpheres.Braid
open LeanK6.TraceBounds.AntipodeTrace
variable {K J : Type*} [Field K] [Ring J] [HopfAlgebra K J]
variable (T : Crossing K J)
local notation "S" => antipode K (A:=J)
local notation "ε" => counit (R:=K) (A:=J)

def partialL (f : Dual K J) : J ⊗[K] J →ₗ[K] J :=
  (TensorProduct.lid K J).toLinearMap.comp (f.rTensor J)
theorem partialL_apply (f : Dual K J) (a b : J) :
    partialL f (a ⊗ₜ[K] b) = f a • b := rfl

theorem partialL_slide (f : Dual K J) (hf : ∀ x y, f (x*y) = f (y*x))
    (g : J) (Q : J ⊗[K] J) :
    partialL f ((g ⊗ₜ[K] 1) * Q) = partialL f (Q * (g ⊗ₜ[K] 1)) := by
  induction Q using TensorProduct.inductionOn with
  | add X Y hx hy => rw [mul_add,add_mul,map_add,map_add,hx,hy]
  | tmul x y => simp only [Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one,partialL_apply,hf g]

theorem monodromy_commute (x : J) :
    T.monodromy * comul x = comul x * T.monodromy := by
  let E := Algebra.TensorProduct.comm K J J
  have h := congrArg E (T.inter_raw x)
  rw [map_mul,map_mul] at h
  have hv : E (TensorProduct.comm K J J (comul x)) = comul x :=
    (TensorProduct.comm K J J).symm_apply_apply _
  rw [hv] at h
  have hf : E T.raw = T.flip := T.flip_raw
  rw [hf] at h
  change T.flip * TensorProduct.comm K J J (comul x) = comul x * T.flip at h
  rw [Crossing.monodromy,mul_assoc,T.inter_raw,← mul_assoc,h,mul_assoc]

theorem erase {x : J} (r : Repr K x (J × J)) :
    ∑ i ∈ r.index, (S (r.left i) ⊗ₜ[K] 1) * comul (r.right i) = (1:J) ⊗ₜ[K] x := by
  let F := (LinearMap.mul K J).comp S
  have hF : F 1 1 = (1:J) := by simp [F]
  have hh := cancel_three r F (by intro z; rw [hF]; exact sum_antipode_mul_eq_smul _)
  rw [hF] at hh
  simp_rw [fun i => (ℛ K (r.right i)).eq.symm,Finset.mul_sum,Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  exact hh

theorem erase' (hs : Function.Involutive S) {x : J} (r : Repr K x (J × J)) :
    ∑ i ∈ r.index, comul (r.right i) * (S (r.left i) ⊗ₜ[K] 1) = (1:J) ⊗ₜ[K] x := by
  have hh := cancel_twisted r
  simp only [square_apply,hs _] at hh
  simp_rw [fun i => (ℛ K (r.right i)).eq.symm,Finset.sum_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one]
  exact hh

theorem central (hs : Function.Involutive S) (f : Dual K J) (hf : ∀ x y, f (x*y) = f (y*x))
    (x : J) : x * T.drinfeld f = T.drinfeld f * x := by
  let r := ℛ K x
  have hh : partialL f (((1:J) ⊗ₜ[K] x) * T.monodromy) =
      partialL f (T.monodromy * ((1:J) ⊗ₜ[K] x)) := by
    conv_lhs => rw [← erase r,Finset.sum_mul,map_sum]
    conv_rhs => rw [← erase' hs r,Finset.mul_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc,← monodromy_commute,partialL_slide f hf,mul_assoc]
  rw [T.monodromy_sum] at hh
  conv_lhs at hh => simp only [Finset.mul_sum]
  conv_rhs at hh => simp only [Finset.sum_mul]
  rw [T.drinfeld_apply]
  conv_lhs => simp only [Finset.mul_sum]
  conv_rhs => simp only [Finset.sum_mul]
  simpa only [map_sum,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one,
    partialL_apply,smul_mul_assoc,mul_smul_comm] using hh

end LeanK6.IntegralTensors.RegularMeridian
