/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/-
The two-sided localization of the commutative enveloping algebra and its flatness.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Extension
public import Mathlib.RingTheory.Flat.Localization

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology.Outside
open Module LinearMap TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
universe u v

attribute [local instance low] envModule wordModule
variable (k : Type u) {R B A : Type v} [Field k] [CommRing R] [Algebra k R]
  [Ring B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  [Ring A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  (S : Submonoid R) (j : B →ₐ[R] A) [IsLocalizedModule S j.toLinearMap]
local notation "C" => R ⊗[k] R
local notation "P" => RelWord k R R
local notation "T" => B ⊗[k] Bᵐᵒᵖ
local notation "T'" => A ⊗[k] Aᵐᵒᵖ
local notation "Q" => RelWord k R B
local notation "Q'" => RelWord k R A

def jointC : T →ₗ[C] T' where
  toFun := joint k j
  map_add' := map_add _
  map_smul' c x := by
    change joint k j (outside k R B c * x) = outside k R A c * joint k j x
    rw [map_mul,joint_out]

theorem jointC_localized : IsLocalizedModule (both k S) (jointC k j) where
  map_units p := (Module.End.isUnit_iff _).mpr (outer_unit k S j p).smul_bijective
  surj z := by
    obtain ⟨p,t,h⟩ := joint_span k S j z
    exact ⟨(t,p),h⟩
  exists_of_eq := by
    intro x y h
    obtain ⟨p,hp⟩ := joint_kill k S j (x-y) ((map_sub _ _ _).trans (sub_eq_zero.mpr h))
    exact ⟨p,sub_eq_zero.mp (by simp only [Submonoid.smul_def,← smul_sub]; exact hp)⟩

variable {D : Type v} [CommRing D] [Algebra k D] [Algebra R D]
  [IsScalarTower k R D] [IsLocalization S D]
local notation "C'" => D ⊗[k] D
local notation "η" => Algebra.ofId R D

variable (R D) in
@[instance_reducible] def twoAlgebra : Algebra C C' :=
  (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R D)
    (IsScalarTower.toAlgHom k R D)).toRingHom.toAlgebra

attribute [local instance low] twoAlgebra

omit [IsLocalization S D] in
theorem two_tmul (r s : R) :
    algebraMap C C' (r ⊗ₜ[k] s) = η r ⊗ₜ[k] η s :=
  Algebra.TensorProduct.map_tmul (IsScalarTower.toAlgHom k R D) (IsScalarTower.toAlgHom k R D) r s

omit [IsLocalization S D] in
theorem two_out (c : C) :
    outside k D D (algebraMap C C' c) = outside k R D c := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [two_tmul,outside,outside,Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul]
    rfl

variable (D R) in
def selfC : C' →ₗ[C] D ⊗[k] Dᵐᵒᵖ where
  toFun := outside k D D
  map_add' := map_add _
  map_smul' c t := by
    change outside k D D (c • t) = outside k R D c * outside k D D t
    rw [Algebra.smul_def,map_mul,two_out]

variable (R) in
def selfOriginal : C →ₗ[C] R ⊗[k] Rᵐᵒᵖ where
  toFun := outside k R R
  map_add' := map_add _
  map_smul' c t := map_mul (outside k R R) c t

variable (R) in
theorem self_bijective : Function.Bijective (outside k R R) := by
  let f : C ≃ₗ[k] R ⊗[k] Rᵐᵒᵖ := (MulOpposite.opLinearEquiv k).lTensor R
  have h : (outside k R R).toLinearMap = f.toLinearMap := by
    apply TensorProduct.ext'
    intro x y
    change outside k R R (x ⊗ₜ[k] y) = f (x ⊗ₜ[k] y)
    rw [outside,Algebra.TensorProduct.map_tmul]
    unfold f
    rw [LinearEquiv.lTensor_tmul]
    rfl
  change Function.Bijective (outside k R R).toLinearMap
  rw [h]
  exact f.bijective

variable (D) in
theorem two_localized : IsLocalization (both k S) C' := by
  have h : IsLocalizedModule S (η).toLinearMap :=
    (isLocalizedModule_iff_isLocalization' S D).mpr inferInstance
  rw [← isLocalizedModule_iff_isLocalization',
    ← IsLocalizedModule.comp_iff_of_bijective_left _ (selfC k R D) (self_bijective k D)]
  have he : (selfC k R D).comp (Algebra.linearMap C C') =
      (jointC k η).comp (selfOriginal k R) := by
    apply LinearMap.ext
    intro c
    change outside k D D (algebraMap C C' c) = joint k η (outside k R R c)
    rw [two_out,joint_out]
  rw [he,IsLocalizedModule.comp_iff_of_bijective_right (both k S) (selfOriginal k R)
    (self_bijective k R)]
  exact jointC_localized k S η

variable [Algebra D A] [IsScalarTower k D A] [IsScalarTower R D A]

omit [IsLocalization S D] in
theorem two_outside (c : C) :
    outside k D A (algebraMap C C' c) = outside k R A c := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [two_tmul,outside,outside,Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul]
    change algebraMap D A (algebraMap R D x) ⊗ₜ[k] MulOpposite.op (algebraMap D A (algebraMap R D y)) =
      algebraMap R A x ⊗ₜ[k] MulOpposite.op (algebraMap R A y)
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]

include S in
theorem env_flat_original {ι : Type*} [Fintype ι] (e : Basis ι D A) :
    Module.Flat C T' := by
  let : IsLocalization (both k S) C' := two_localized k S D
  let : IsScalarTower C C' T' := IsScalarTower.of_algebraMap_smul fun c x => by
    rw [env_smul,env_smul,two_outside]
  exact (Module.flat_iff_of_isLocalization C' (both k S) T').mp (env_flat k e)

end Divisibility.InvariantHomology.Outside
