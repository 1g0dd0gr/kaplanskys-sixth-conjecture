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

public import LeanK6.ColoredSpheres.RibbonOperators.FreeStar
public import LeanK6.ColoredSpheres.RelativeHomology.Slide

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
open Module Coalgebra HopfAlgebra TensorProduct Orbit RibbonOperators
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal
open scoped TensorProduct Classical

variable {k J X B D I : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  [AddCommGroup X] [Module k X] [Ring B] [Algebra k B] [Fintype D]
  (T : Crossing k J) (τ : J →ₐ[k] End k X) (b : Basis D k X) (ρ : J →ₐ[k] End k B)


variable {Y Z : Type*} [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    (π : J →ₐ[k] End k Y) (σ : J →ₐ[k] End k Z)

theorem separate (a : End k X) (L : Y →ₗ[k] Z) (t : X ⊗[k] Y) :
    L.lTensor X (a.rTensor Y t) = a.rTensor Z (L.lTensor X t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => rfl

theorem untensor (L : Y →ₗ[k] Z) (t : X ⊗[k] Y)
    (h : ∀ g, L.lTensor X (pair τ π g t) = pair τ σ g (L.lTensor X t))
    (g : J) :
    L.lTensor X ((π g).lTensor X t) = (σ g).lTensor X (L.lTensor X t) := by
  rw [← right_end τ π,← right_end τ σ,← mixed_cancel (ℛ k g)]
  simp only [map_sum,LinearMap.sum_apply,map_mul,mul_apply_eq_comp,left_end]
  apply Finset.sum_congr rfl
  intro i _
  rw [separate,← pair_eq,← pair_eq,h]

theorem expand_inverse (t : X ⊗[k] Y) :
    (T.block π τ).symm t =
      ∑ i, TensorProduct.comm k X Y
        ((τ (T.r i)).rTensor Y (((π (antipode k (T.l i))).lTensor X) t)) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy,Finset.sum_add_distrib]
  | tmul x y => rw [block_symm_tmul]; rfl

theorem inverse_natural_at (L : Y →ₗ[k] Z) (t : X ⊗[k] Y)
    (h : ∀ g, L.lTensor X (pair τ π g t) = pair τ σ g (L.lTensor X t)) :
    (T.block σ τ).symm (L.lTensor X t) =
      L.rTensor X ((T.block π τ).symm t) := by
  have flip (u : X ⊗[k] Y) :
      L.rTensor X (TensorProduct.comm k X Y u) = TensorProduct.comm k X Z (L.lTensor X u) := by
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => rfl
  rw [expand_inverse,expand_inverse,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [flip,separate,untensor τ π σ L t h]

theorem fixed_pair (u : X) (hu : u ∈ invSpace τ) (y : Y) (g : J) :
    pair τ π g (u ⊗ₜ[k] y) = u ⊗ₜ[k] π g y := by
  have e : ∑ i ∈ (ℛ k g).index, counit (R:=k) ((ℛ k g).left i) • (ℛ k g).right i = g := by
    simpa only [map_sum,TensorProduct.lid_tmul,one_smul] using
      congrArg (TensorProduct.lid k J) (sum_counit_tmul_eq (ℛ k g))
  rw [pair_apply τ π (ℛ k g)]
  conv_rhs => rw [← e]
  simp only [hu _,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,tmul_sum,smul_tmul]

theorem fixed_second (a : B) {u : X} (hu : u ∈ invSpace τ) :
    T.block ρ τ (a ⊗ₜ[k] u) = u ⊗ₜ[k] a := by
  have h := congrArg (acts ρ a) T.counit_r
  simp only [map_sum,map_smul,acts_apply,map_one,one_apply_eq_self] at h
  rw [block_tmul]
  simp only [hu _,smul_tmul,← tmul_sum,h]

theorem double_inverse (a : B) {u : X ⊗[k] B} (hu : u ∈ invSpace (pair τ ρ)) :
    (T.block (pair ρ ρ) τ).symm (TensorProduct.assoc k X B B (u ⊗ₜ[k] a)) =
      (T.block ρ ρ).toLinearMap.rTensor X ((TensorProduct.assoc k B B X).symm
        (a ⊗ₜ[k] (T.block ρ τ).symm u)) := by
  have hw : (T.block ρ τ).symm u ∈ invSpace (pair ρ τ) := by
    intro g
    exact (equiv_symm (pair ρ τ) (pair τ ρ) (T.block ρ τ)
      (T.block_equivariant ρ τ) g u).symm.trans
      ((congrArg (T.block ρ τ).symm (hu g)).trans (map_smul _ _ _))
  apply (T.block (pair ρ ρ) τ).symm_apply_eq.mpr
  rw [block_left,← block_right, T.fixed_second (pair ρ τ) ρ a hw,
    LinearMap.rTensor_tmul,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]

theorem multiply_after_cross (hb : Channel.Braided ρ T) (a : B) (w : B ⊗[k] X) :
    (LinearMap.mul' k B).rTensor X
      ((T.block ρ ρ).toLinearMap.rTensor X
        ((TensorProduct.assoc k B B X).symm (a ⊗ₜ[k] w))) =
        (LinearMap.mulLeft k a).rTensor X w := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => simp only [tmul_add,map_add,hx,hy]
  | tmul z x =>
    rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
      LinearEquiv.coe_toLinearMap,Channel.braided_mul ρ T hb]
    rfl

def IsColumn (u : X ⊗[k] B) : Prop :=
  ∀ g a, pair τ ρ g (right k X B (u ⊗ₜ[k] a)) = right k X B (u ⊗ₜ[k] ρ g a)

theorem inverse_right (hb : Channel.Braided ρ T) {u : X ⊗[k] B}
    (hu : u ∈ invSpace (pair τ ρ)) (h : IsColumn τ ρ u) (a : B) :
    (T.block ρ τ).symm (right k X B (u ⊗ₜ[k] a)) =
      (LinearMap.mulLeft k a).rTensor X ((T.block ρ τ).symm u) := by
  let t := TensorProduct.assoc k X B B (u ⊗ₜ[k] a)
  have eq (g : J) : (LinearMap.mul' k B).lTensor X (pair τ (pair ρ ρ) g t) =
      pair τ ρ g ((LinearMap.mul' k B).lTensor X t) := by
    have e := reassoc τ ρ ρ g (u ⊗ₜ[k] a)
    rw [fixed_pair (pair τ ρ) ρ u hu a g] at e
    simp only [LinearEquiv.coe_toLinearMap] at e
    unfold t
    rw [← e]
    exact (h g a).symm
  exact (T.inverse_natural_at τ (pair ρ ρ) ρ (LinearMap.mul' k B) t eq).trans
    (by unfold t; rw [T.double_inverse τ ρ a hu,
      T.multiply_after_cross ρ hb])

theorem leftBasis_column (hb : Channel.Braided ρ T) {u : X ⊗[k] B}
    (hu : u ∈ invSpace (pair τ ρ)) (h : IsColumn τ ρ u) (a : B) (d : D) :
    T.leftBasis τ b ρ (right k X B (u ⊗ₜ[k] a)) d = a * T.leftBasis τ b ρ u d := by
  simp only [leftBasis,LinearEquiv.trans_apply,inverse_right T τ ρ hb hu h]
  generalize (T.block ρ τ).symm u = w
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy,mul_add]
  | tmul z x =>
    rw [LinearMap.rTensor_tmul, TensorProduct.comm_tmul, TensorProduct.comm_tmul,
      coordinates_tmul,coordinates_tmul,mul_smul_comm]
    rfl

def leftCoordinates : (D → B) ≃ₗ[k] (D → B) :=
  (coordinates b B).symm.trans (T.leftBasis τ b ρ)

theorem leftCoordinates_apply (v : X ⊗[k] B) :
    T.leftCoordinates τ b ρ (coordinates b B v) = T.leftBasis τ b ρ v := by
  rw [leftCoordinates,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

def crossingAction : B →ₐ[k] End k (D → B) :=
  (LinearEquiv.conjAlgEquiv k (T.leftCoordinates τ b ρ).symm).toAlgHom.comp
    (Balanced.regular k B D)

theorem crossingAction_coordinates (a : B) (v : D → B) (d : D) :
    T.leftCoordinates τ b ρ (T.crossingAction τ b ρ a v) d =
      a * T.leftCoordinates τ b ρ v d := by
  let e := T.leftCoordinates τ b ρ
  change e (e.symm (Balanced.regular k B D a (e v))) d = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem crossingAction_left (hm : MultActionCompat ρ) (hu : Channel.UnitAction ρ)
    (a : B) (v : X ⊗[k] B) :
    T.crossingAction τ b ρ a (coordinates b B v) =
      coordinates b B (T.leftAction τ ρ hm hu a v) := by
  apply (T.leftCoordinates τ b ρ).injective
  funext d
  rw [crossingAction_coordinates,leftCoordinates_apply,leftCoordinates_apply,
    leftBasis_mul]

variable [Fintype I] (u : I → X ⊗[k] B)

theorem columns_compatible (hb : Channel.Braided ρ T)
    (hu : ∀ i, u i ∈ invSpace (pair τ ρ)) (hc : ∀ i, IsColumn τ ρ (u i)) :
    Balanced.Compatible (T.crossingAction τ b ρ) (columns k (vectors b u)) := by
  intro a y
  apply (T.leftCoordinates τ b ρ).injective
  funext d
  rw [crossingAction_coordinates,columns_vectors,columns_vectors,
    leftCoordinates_apply,leftCoordinates_apply,extendVectors_apply,extendVectors_apply,
    map_sum,map_sum,Finset.sum_apply,Finset.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [T.leftBasis_column τ b ρ hb (hu i) (hc i),
    T.leftBasis_column τ b ρ hb (hu i) (hc i),Balanced.regular_apply,mul_assoc]

end LeanK6.ColoredSpheres.Braid.Crossing
end
