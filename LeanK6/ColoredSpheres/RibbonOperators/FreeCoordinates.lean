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

public import LeanK6.ColoredSpheres.RibbonOperators.FreeAction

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

def coordinates (B : Type*) [AddCommGroup B] [Module k B] : X ⊗[k] B ≃ₗ[k] (D → B) :=
  ((TensorProduct.comm k X B).trans (b.equivFun.lTensor B)).trans
    (TensorProduct.piScalarRight k k B D)

section
variable {B : Type*} [AddCommGroup B] [Module k B]

theorem coordinates_tmul (x : X) (z : B) (d : D) :
    coordinates b B (x ⊗ₜ[k] z) d = b.repr x d • z := by
  rw [coordinates,LinearEquiv.trans_apply,LinearEquiv.trans_apply,TensorProduct.comm_tmul,
    LinearEquiv.lTensor_tmul,piScalarRight_apply,piScalarRightHom_tmul]
  rfl

theorem coordinates_symm (v : D → B) :
    (coordinates b B).symm v = ∑ d, b d ⊗ₜ[k] v d := by
  apply (coordinates b B).injective
  rw [LinearEquiv.apply_symm_apply,map_sum]
  funext d
  simp [Finset.sum_apply,coordinates_tmul,Basis.repr_self,Finsupp.single_apply]

end

theorem coordinates_right (u : X ⊗[k] B) (z : B) (d : D) :
    coordinates b B (right k X B (u ⊗ₜ[k] z)) d = coordinates b B u d * z := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [add_tmul,map_add,Pi.add_apply,hu,hv,add_mul]
  | tmul x w => rw [right_tmul,coordinates_tmul,coordinates_tmul,smul_mul_assoc]

theorem right_map (u : X ⊗[k] B) (z : B) :
    right k X B (u ⊗ₜ[k] z) = (LinearMap.mulRight k z).lTensor X u := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [add_tmul,map_add,hu,hv]
  | tmul x w => rfl

def leftBasis : X ⊗[k] B ≃ₗ[k] (D → B) :=
  ((T.block ρ τ).symm.trans (TensorProduct.comm k B X)).trans (coordinates b B)

theorem leftBasis_block (a : B) (x : X) (d : D) :
    T.leftBasis τ b ρ (T.block ρ τ (a ⊗ₜ[k] x)) d = b.repr x d • a := by
  rw [leftBasis,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply,TensorProduct.comm_tmul,coordinates_tmul]

theorem leftBasis_mul (hm : MultActionCompat ρ) (hu : Channel.UnitAction ρ)
    (z : B) (u : X ⊗[k] B) (d : D) :
    T.leftBasis τ b ρ (T.leftAction τ ρ hm hu z u) d = z * T.leftBasis τ b ρ u d := by
  obtain ⟨w,rfl⟩ := (T.block ρ τ).surjective u
  induction w using TensorProduct.inductionOn with
  | add v w hv hw => simp only [map_add,Pi.add_apply,hv,hw,mul_add]
  | tmul a x =>
    rw [← block_left_linear,LinearMap.rTensor_tmul,leftBasis_block,leftBasis_block,mul_smul_comm]
    rfl

include b in
theorem free_right_exact {S R : Type*} [Fintype S] [Fintype R]
    (hm : MultActionCompat ρ) (hu : Channel.UnitAction ρ)
    {f : (S → B) →ₗ[k] R → B} (hf : Balanced.RightLinear f) (hi : Function.Injective f) :
    Function.Injective (Balanced.tensor hf (Balanced.left_id (T.leftAction τ ρ hm hu))) :=
  Balanced.tensor_right_injective hf hi (T.leftBasis τ b ρ) (T.leftBasis_mul τ b ρ hm hu)

variable [Fintype I] (u : I → X ⊗[k] B)

def vectors (i : I) : D → B := coordinates b B (u i)

def extendVectors : (I → B) →ₗ[k] X ⊗[k] B :=
  ∑ i, (right k X B).comp (((TensorProduct.mk k (X ⊗[k] B) B) (u i)).comp (LinearMap.proj i))

theorem extendVectors_apply (y : I → B) :
    extendVectors u y = ∑ i, right k X B (u i ⊗ₜ[k] y i) := by
  rw [extendVectors,LinearMap.sum_apply]
  rfl

theorem columns_vectors (y : I → B) :
    columns k (vectors b u) y = coordinates b B (extendVectors u y) := by
  rw [extendVectors_apply,map_sum]
  funext d
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (coordinates_right b (u i) (y i) d).symm

theorem extendVectors_unique [DecidableEq I] (f : (I → B) →ₗ[k] X ⊗[k] B)
    (hr : ∀ (c : I → B) (z : B), f (fun i => c i * z) = (LinearMap.mulRight k z).lTensor X (f c)) :
    extendVectors (fun i => f (Pi.single i 1)) = f := by
  apply LinearMap.ext
  intro y
  have h : y = ∑ i, fun j => (Pi.single i 1 : I → B) j * y i := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [extendVectors_apply]
  conv_rhs => rw [h,map_sum]
  exact Finset.sum_congr rfl fun i _ => (right_map _ _).trans (hr _ _).symm

end LeanK6.ColoredSpheres.Braid.Crossing
end
