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

public import LeanK6.ColoredSpheres.RelativeHomology.PairTurn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
On invariant tensors the cyclic motion of four disks acts by ordinary cyclic
permutation.
-/
noncomputable section
open Module TensorProduct LinearMap HopfAlgebra Coalgebra
namespace LeanK6.PeriodMaps.Unpack
open LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5000
universe u v
variable {k : Type u} {B : Type v} [Field k] [Ring B] [Algebra k B]
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres Braid.RibbonOperators InvariantIntegral
variable {J : Type*} [Ring J] [HopfAlgebra k J] (τ : J →ₐ[k] Module.End k B)
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid
variable {n : ℕ} {d : Fin n → ℕ} (σ : J ≃ₐ[k] SplitAlg k d)
variable (T : LeanK6.ColoredSpheres.Braid.Crossing k J)
  (hs : Function.Involutive (antipode k (A:=J))) (hm : MultActionCompat τ)
  (ht : τ T.curl = 1)
local notation "S" => antipode k (A:=J)
open LeanK6.TraceBounds.Diagonal
variable {X : Type*} [AddCommGroup X] [Module k X] (a : J →ₐ[k] Module.End k X)

include hs in
theorem spin_step (x y : J) (z : X ⊗[k] B) (hz : z ∈ invSpace (pair a τ)) :
    pairAction a τ (x ⊗ₜ[k] y) z =
      pairAction a τ ((1:J) ⊗ₜ[k] (y * S x)) z := by
  have eq : x ⊗ₜ[k] y = ((1:J) ⊗ₜ[k] y) * (x ⊗ₜ[k] (1:J)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]
  have h := slide_symm a τ hs x z hz
  rw [eq,map_mul,mul_apply_eq_comp,left_end,h,← right_end,
    ← mul_apply_eq_comp,← map_mul,Algebra.TensorProduct.tmul_mul_tmul,one_mul]

include hs ht in
theorem spin_eq (z : X ⊗[k] B) (hz : z ∈ invSpace (pair a τ)) :
    T.block a τ z = TensorProduct.comm k X B z := by
  rw [T.block_apply]
  congr 1
  calc
    pairAction a τ T.raw z = pairAction a τ ((1:J) ⊗ₜ[k] T.curl) z := by
      simp only [Crossing.raw,Crossing.curl,TensorProduct.tmul_sum,map_sum,LinearMap.sum_apply]
      exact Finset.sum_congr rfl (fun i _ => spin_step τ hs a _ _ z hz)
    _ = z := by
      rw [right_end,ht]
      change TensorProduct.map (LinearMap.id : X →ₗ[k] X) (LinearMap.id : B →ₗ[k] B) z = z
      rw [TensorProduct.map_id]; rfl

def spin (m : ℕ) : Payload k B (m+1) ≃ₗ[k] Payload k B (m+1) :=
  (gather k B m).trans (T.block (tensorAct τ m) τ)

include hs ht in
theorem spin_fixed (m : ℕ) (x : Payload k B (m+1)) (hx : x ∈ invSpace (tensorAct τ (m+1))) :
    spin τ T m x = peel k B m x := by
  have h : gather k B m x ∈ invSpace (pair (tensorAct τ m) τ) := by
    intro g
    have he := gather_equiv τ m g x
    rw [hx g,map_smul] at he
    exact he.symm
  rw [spin,LinearEquiv.trans_apply,spin_eq τ T hs ht _ _ h,peel_gather]

end LeanK6.PeriodMaps.Unpack

