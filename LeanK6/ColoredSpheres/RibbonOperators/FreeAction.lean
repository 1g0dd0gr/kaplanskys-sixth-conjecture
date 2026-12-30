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

public import LeanK6.Rigidity.PeriodMaps.FreeFactors
public import LeanK6.ColoredSpheres.RibbonOperators.Wire
public import LeanK6.ColoredSpheres.RibbonOperators.Word
public import Mathlib.LinearAlgebra.TensorProduct.Pi

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4000

namespace LeanK6.ColoredSpheres.Braid.Crossing
open Module HopfAlgebra TensorProduct Orbit RibbonOperators
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal
open scoped TensorProduct Classical

variable {k J X B D I : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  [AddCommGroup X] [Module k X] [Ring B] [Algebra k B] [Fintype D]
  (T : Crossing k J) (τ : J →ₐ[k] End k X) (b : Basis D k X) (ρ : J →ₐ[k] End k B)

def right (k X B : Type*) [Field k] [Ring B] [Algebra k B]
    [AddCommGroup X] [Module k X] : (X ⊗[k] B) ⊗[k] B →ₗ[k] X ⊗[k] B :=
  ((LinearMap.mul' k B).lTensor X).comp (TensorProduct.assoc k X B B).toLinearMap

theorem right_tmul (x : X) (z w : B) :
    right k X B ((x ⊗ₜ[k] z) ⊗ₜ[k] w) = x ⊗ₜ[k] (z*w) := rfl

def crossed : B →ₗ[k] End k (X ⊗[k] B) :=
  TensorProduct.curry <| (right k X B).comp
    (((T.block ρ τ).toLinearMap.rTensor B).comp (TensorProduct.assoc k B X B).symm.toLinearMap)

theorem crossed_slide (a : B) (x : X) (z : B) :
    T.crossed τ ρ a (x ⊗ₜ[k] z) =
      right k X B ((T.block ρ τ (a ⊗ₜ[k] x)) ⊗ₜ[k] z) := rfl

theorem crossed_tmul (a : B) (x : X) (z : B) :
    T.crossed τ ρ a (x ⊗ₜ[k] z) =
      ∑ t, τ (T.r t) x ⊗ₜ[k] (ρ (T.l t) a * z) := by
  rw [crossed_slide,block_tmul,sum_tmul,map_sum]
  rfl

theorem crossed_unit (a : B) (x : X) :
    T.crossed τ ρ a (x ⊗ₜ[k] (1 : B)) = T.block ρ τ (a ⊗ₜ[k] x) := by
  simp only [crossed_tmul,mul_one,block_tmul]

theorem crossed_right (a : B) (v : X ⊗[k] B) (z : B) :
    T.crossed τ ρ a (right k X B (v ⊗ₜ[k] z)) =
      right k X B (T.crossed τ ρ a v ⊗ₜ[k] z) := by
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => simp only [add_tmul,map_add,hv,hw]
  | tmul x b => simp only [right_tmul,crossed_tmul,sum_tmul,map_sum,mul_assoc]

theorem crossed_braided (hb : Channel.Braided ρ T) (a : B) (v : X ⊗[k] B) :
    T.crossed τ ρ a v =
      right k X B (T.block ρ (pair τ ρ) (a ⊗ₜ[k] v)) := by
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => rw [map_add,tmul_add,map_add,map_add,hv,hw]
  | tmul x b =>
    rw [block_pair_right,Finset.sum_comm,crossed_tmul,map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hb,map_sum,tmul_sum]
    rfl

theorem crossed_fixed (hb : Channel.Braided ρ T) {u : X ⊗[k] B}
    (hu : u ∈ invSpace (pair τ ρ)) (a : B) :
    T.crossed τ ρ a u = right k X B (u ⊗ₜ[k] a) := by
  rw [crossed_braided T τ ρ hb,block_tmul]
  have h := congrArg (acts ρ a) T.counit_r
  simp only [map_sum,map_smul,acts_apply,map_one,one_apply_eq_self] at h
  simp only [hu _,smul_tmul,← tmul_sum,h]

def outerLeft (B : Type*) [Ring B] [Algebra k B] :
    J ⊗[k] B →ₐ[k] End k (X ⊗[k] B) := by
  let f := (TensorProduct.lift (TensorProduct.mapBilinear (.id k) X B X B)).comp
    (TensorProduct.map τ.toLinearMap (Algebra.lmul k B).toLinearMap)
  apply Algebra.TensorProduct.algHomOfLinearMapTensorProduct f
  · intro a b c d
    simp only [f,LinearMap.comp_apply,TensorProduct.map_tmul,TensorProduct.lift.tmul,
      TensorProduct.mapBilinear_apply,AlgHom.toLinearMap_apply,map_mul,TensorProduct.map_mul]
  · simp only [f,LinearMap.comp_apply,TensorProduct.map_tmul,TensorProduct.lift.tmul,
      TensorProduct.mapBilinear_apply,AlgHom.toLinearMap_apply,map_one,TensorProduct.map_one]

theorem outerLeft_tmul (a : J) (z : B) (x : X) (w : B) :
    outerLeft τ B (a ⊗ₜ[k] z) (x ⊗ₜ[k] w) = τ a x ⊗ₜ[k] (z*w) := rfl

theorem crossed_wire (z : B) :
    T.crossed τ ρ z = outerLeft τ B (Channel.wire ρ T z) := by
  apply TensorProduct.ext'
  intro x w
  rw [crossed_tmul,Channel.wire_apply,map_sum,LinearMap.sum_apply]
  rfl

def leftAction (hm : MultActionCompat ρ) (hu : Channel.UnitAction ρ) :
    B →ₐ[k] End k (X ⊗[k] B) :=
  AlgHom.ofLinearMap (T.crossed τ ρ)
    (by rw [crossed_wire,Channel.wire_unit ρ T hu,map_one])
    (fun a z => by simp only [crossed_wire,Channel.wire_product ρ T hm,map_mul])

theorem leftAction_apply (hm : MultActionCompat ρ) (hu : Channel.UnitAction ρ)
    (a : B) (u : X ⊗[k] B) : T.leftAction τ ρ hm hu a u = T.crossed τ ρ a u := rfl

theorem block_left_linear (hm : MultActionCompat ρ) (hu : Channel.UnitAction ρ)
    (a : B) (u : B ⊗[k] X) :
    T.block ρ τ ((LinearMap.mulLeft k a).rTensor X u) =
      T.leftAction τ ρ hm hu a (T.block ρ τ u) := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul z x =>
    change T.block ρ τ ((a*z) ⊗ₜ[k] x) = _
    rw [← crossed_unit,← crossed_unit]
    change T.leftAction τ ρ hm hu (a*z) (x ⊗ₜ[k] (1 : B)) =
      T.leftAction τ ρ hm hu a (T.leftAction τ ρ hm hu z (x ⊗ₜ[k] (1 : B)))
    rw [map_mul]; rfl

end LeanK6.ColoredSpheres.Braid.Crossing
end
