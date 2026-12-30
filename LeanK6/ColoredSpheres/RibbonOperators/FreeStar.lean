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

public import LeanK6.ColoredSpheres.RibbonOperators.FreeCoordinates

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

variable {Y : Type*} [AddCommGroup Y] [Module k Y] (σ : J →ₐ[k] End k Y)

def star : (X ⊗[k] B) ⊗[k] (Y ⊗[k] B) →ₗ[k] (X ⊗[k] Y) ⊗[k] B :=
  (TensorProduct.assoc k X Y B).symm.toLinearMap.comp
    (((TensorProduct.lift (T.crossed σ ρ)).lTensor X).comp
      (TensorProduct.assoc k X B (Y ⊗[k] B)).toLinearMap)

theorem star_tmul (x : X) (a : B) (u : Y ⊗[k] B) :
    T.star ρ σ ((x ⊗ₜ[k] a) ⊗ₜ[k] u) =
      (TensorProduct.assoc k X Y B).symm (x ⊗ₜ[k] T.crossed σ ρ a u) := rfl

theorem block_fixed {u : Y ⊗[k] B} (hu : u ∈ invSpace (pair σ ρ)) (x : X) :
    T.block (pair σ ρ) τ (u ⊗ₜ[k] x) = x ⊗ₜ[k] u := by
  have h := congrArg (acts τ x) T.counit_l
  simp only [map_sum,map_smul,acts_apply,map_one,one_apply_eq_self] at h
  rw [block_tmul]
  simp only [hu _,← smul_tmul,← sum_tmul,h]

def moveRight (u : Y ⊗[k] B) (x : X) : (Y ⊗[k] X) ⊗[k] B :=
  (TensorProduct.assoc k Y X B).symm
    ((T.block ρ τ).toLinearMap.lTensor Y
      (TensorProduct.assoc k Y B X (u ⊗ₜ[k] x)))

theorem negative_slide {u : Y ⊗[k] B} (hu : u ∈ invSpace (pair σ ρ)) (x : X) :
    (T.block σ τ).symm.toLinearMap.rTensor B ((TensorProduct.assoc k X Y B).symm (x ⊗ₜ[k] u)) =
      T.moveRight τ ρ u x := by
  apply (LinearEquiv.rTensor B (T.block σ τ)).symm_apply_eq.mpr
  apply (TensorProduct.assoc k X Y B).injective
  rw [LinearEquiv.apply_symm_apply,← T.block_fixed τ ρ σ hu x,block_left]
  rfl

theorem insert_right (x : X) (u : Y ⊗[k] B) (a : B) :
    (TensorProduct.assoc k X Y B).symm (x ⊗ₜ[k] right k Y B (u ⊗ₜ[k] a)) =
      right k (X ⊗[k] Y) B
        (((TensorProduct.assoc k X Y B).symm (x ⊗ₜ[k] u)) ⊗ₜ[k] a) := by
  induction u using TensorProduct.inductionOn with
  | add v w hv hw => simp only [add_tmul,tmul_add,map_add,hv,hw]
  | tmul y z => rfl

theorem star_fixed (hb : Channel.Braided ρ T) {u : Y ⊗[k] B} (hu : u ∈ invSpace (pair σ ρ))
    (x : X) (a : B) :
    T.star ρ σ ((x ⊗ₜ[k] a) ⊗ₜ[k] u) =
      right k (X ⊗[k] Y) B
        (((TensorProduct.assoc k X Y B).symm (x ⊗ₜ[k] u)) ⊗ₜ[k] a) := by
  rw [star_tmul,crossed_fixed T σ ρ hb hu,insert_right]

theorem star_moved (u : Y ⊗[k] B) (x : X) (a : B) :
    T.star ρ τ (u ⊗ₜ[k] (x ⊗ₜ[k] a)) =
      right k (Y ⊗[k] X) B (T.moveRight τ ρ u x ⊗ₜ[k] a) := by
  induction u using TensorProduct.inductionOn with
  | add v w hv hw => simp only [moveRight,add_tmul,map_add] at *; rw [hv,hw]
  | tmul y z =>
    rw [star_tmul,crossed_slide,insert_right]
    rfl

theorem right_natural (f : X →ₗ[k] Y) (v : X ⊗[k] B) (a : B) :
    f.rTensor B (right k X B (v ⊗ₜ[k] a)) =
      right k Y B (f.rTensor B v ⊗ₜ[k] a) := by
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => simp only [add_tmul,map_add,hv,hw]
  | tmul x z => rfl

theorem negative_star (hb : Channel.Braided ρ T)
    {u : Y ⊗[k] B} (hu : u ∈ invSpace (pair σ ρ)) (v : X ⊗[k] B) :
    (T.block σ τ).symm.toLinearMap.rTensor B (T.star ρ σ (v ⊗ₜ[k] u)) =
      T.star ρ τ (u ⊗ₜ[k] v) := by
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => rw [add_tmul,map_add,map_add,tmul_add,map_add,hv,hw]
  | tmul x a =>
    rw [star_fixed T ρ σ hb hu,right_natural,negative_slide T τ ρ σ hu,star_moved]

def freeTensor (hm : MultActionCompat ρ) (hu : Channel.UnitAction ρ) :
    Balanced.Product D (T.leftAction σ ρ hm hu) ≃ₗ[k] (X ⊗[k] Y) ⊗[k] B :=
  ((Balanced.free D (T.leftAction σ ρ hm hu)).trans (coordinates b (Y ⊗[k] B)).symm).trans
    (TensorProduct.assoc k X Y B).symm

theorem freeTensor_pure (hm : MultActionCompat ρ) (hu : Channel.UnitAction ρ)
    (v : X ⊗[k] B) (u : Y ⊗[k] B) :
    T.freeTensor b ρ σ hm hu
      (Balanced.pure D (T.leftAction σ ρ hm hu) (coordinates b B v) u) =
      T.star ρ σ (v ⊗ₜ[k] u) := by
  induction v using TensorProduct.inductionOn with
  | add v w hv hw =>
    simp only [Balanced.pure,map_add,add_tmul] at *
    rw [hv,hw]
  | tmul x a =>
    rw [star_tmul,freeTensor,LinearEquiv.trans_apply,LinearEquiv.trans_apply]
    congr 1
    apply (coordinates b _).symm_apply_eq.mpr
    funext d
    rw [Balanced.free_pure,coordinates_tmul,coordinates_tmul,map_smul,LinearMap.smul_apply,
      leftAction_apply]

include b in
theorem star_balanced (hm : MultActionCompat ρ) (hu : Channel.UnitAction ρ)
    (v : X ⊗[k] B) (a : B) (u : Y ⊗[k] B) :
    T.star ρ σ (right k X B (v ⊗ₜ[k] a) ⊗ₜ[k] u) =
      T.star ρ σ (v ⊗ₜ[k] T.leftAction σ ρ hm hu a u) := by
  rw [← T.freeTensor_pure b ρ σ hm hu,← T.freeTensor_pure b ρ σ hm hu]
  have h : coordinates b B (right k X B (v ⊗ₜ[k] a)) =
      fun d => coordinates b B v d * a := funext (coordinates_right b v a)
  rw [h,Balanced.balanced]

def contract (φ : B →ₗ[k] k) : X ⊗[k] B →ₗ[k] X :=
  (TensorProduct.rid k X).toLinearMap.comp (φ.lTensor X)

theorem contract_tmul (φ : B →ₗ[k] k) (x : X) (z : B) :
    contract φ (x ⊗ₜ[k] z) = φ z • x := rfl

theorem contract_natural (φ : B →ₗ[k] k) (f : X →ₗ[k] Y) (v : X ⊗[k] B) :
    contract φ (f.rTensor B v) = f (contract φ v) := by
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => rw [map_add,map_add,map_add,map_add,hv,hw]
  | tmul x a => rw [LinearMap.rTensor_tmul,contract_tmul,contract_tmul,map_smul]

theorem contract_star {E : Type*} [Fintype E] (c : Basis E k Y)
    (hb : Channel.Braided ρ T) {u : Y ⊗[k] B} (hu : u ∈ invSpace (pair σ ρ))
    (v : X ⊗[k] B) (φ : B →ₗ[k] k) (a : D) (d : E) :
    (b.tensorProduct c).equivFun (contract φ (T.star ρ σ (v ⊗ₜ[k] u))) (a,d) =
      φ (coordinates c B u d * coordinates b B v a) := by
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => simp only [add_tmul,map_add,Pi.add_apply,hv,hw,mul_add]
  | tmul x z =>
    rw [star_fixed T ρ σ hb hu]
    clear hu
    induction u using TensorProduct.inductionOn with
    | add u w hu hw => simp only [tmul_add,add_tmul,map_add,Pi.add_apply,hu,hw,add_mul]
    | tmul y w =>
      simp only [TensorProduct.assoc_symm_tmul,right_tmul,contract_tmul,map_smul,
        Pi.smul_apply,Basis.equivFun_apply,Basis.tensorProduct_repr_tmul_apply,
        coordinates_tmul,smul_mul_assoc,mul_smul_comm,smul_eq_mul]
      ring

end LeanK6.ColoredSpheres.Braid.Crossing
end
