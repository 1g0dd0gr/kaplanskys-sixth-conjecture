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
The enveloping algebra of a finite free central algebra is flat over
the tensor square of the base, by the coordinates at its two ends.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.RelFree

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

variable (k : Type u) {R B : Type v} [Field k] [CommRing R] [Algebra k R]
  [Ring B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
local notation "T" => B ⊗[k] Bᵐᵒᵖ
local notation "C" => R ⊗[k] R

variable (R B) in
@[instance_reducible] def envModule : Module C T := outModule k R B T

variable (R B) in
@[instance_reducible] def wordModule (n : ℕ) : Module C (RelWord k R B n) :=
  outModule k R B (RelWord k R B n)

attribute [local instance low] envModule wordModule

theorem env_smul (r : C) (t : T) : r • t = outside k R B r * t := rfl

theorem env_tmul (r s : R) (a b : B) :
    (r ⊗ₜ[k] s) • (a ⊗ₜ[k] MulOpposite.op b) = (r • a) ⊗ₜ[k] MulOpposite.op (s • b) := by
  rw [env_smul,outside,Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.smul_def,Algebra.smul_def,Algebra.commutes s]
  rfl

variable {ι : Type*} [Fintype ι] (e : Basis ι R B)

def envBasis (i : ι × ι) : T := e i.1 ⊗ₜ[k] MulOpposite.op (e i.2)

def envCoordK (i : ι × ι) : T →ₗ[k] C :=
  TensorProduct.map ((e.coord i.1).restrictScalars k)
    (((e.coord i.2).restrictScalars k).comp (MulOpposite.opLinearEquiv k).symm.toLinearMap)

omit [Fintype ι] in
theorem envCoord_tmul (i : ι × ι) (a b : B) :
    envCoordK k e i (a ⊗ₜ[k] MulOpposite.op b) = e.repr a i.1 ⊗ₜ[k] e.repr b i.2 := by
  rw [envCoordK,TensorProduct.map_tmul]
  rfl

def envCoord (i : ι × ι) : T →ₗ[C] C where
  toFun := envCoordK k e i
  map_add' := map_add _
  map_smul' r z := by
    change envCoordK k e i (r • z) = r * envCoordK k e i z
    induction r using TensorProduct.inductionOn with
    | add x y hx hy => rw [add_smul,map_add,hx,hy,add_mul]
    | tmul r s =>
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,mul_add]
      | tmul a b =>
        rw [show b = MulOpposite.op b.unop from rfl,env_tmul,envCoord_tmul,envCoord_tmul,
          Algebra.TensorProduct.tmul_mul_tmul,map_smul,map_smul,_root_.smul_apply,
          _root_.smul_apply,smul_eq_mul,smul_eq_mul]

theorem env_sum (z : T) : ∑ i, envCoord k e i z • envBasis k e i = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,add_smul,Finset.sum_add_distrib,hx,hy]
  | tmul a b =>
    rw [show b = MulOpposite.op b.unop from rfl,Fintype.sum_prod_type]
    change ∑ i, ∑ j, envCoordK k e (i,j) (a ⊗ₜ[k] MulOpposite.op b.unop) •
      (e i ⊗ₜ[k] MulOpposite.op (e j)) = _
    simp only [envCoord_tmul,env_tmul,← TensorProduct.tmul_sum,
      e.sum_repr,← TensorProduct.sum_tmul]
    change a ⊗ₜ[k] ∑ i, (MulOpposite.opLinearEquiv R) (e.repr b.unop i • e i) = _
    rw [← map_sum,e.sum_repr]
    rfl

include e in
theorem env_flat : Module.Flat C T := by
  let p : T →ₗ[C] (ι × ι → C) := LinearMap.pi (envCoord k e)
  let q : (ι × ι → C) →ₗ[C] T :=
    ∑ i, (LinearMap.toSpanSingleton C T (envBasis k e i)).comp (LinearMap.proj i)
  apply Module.Flat.of_retract p q
  apply LinearMap.ext
  intro t
  simpa only [q,p,comp_apply,LinearMap.sum_apply,toSpanSingleton_apply,
    LinearMap.proj_apply,LinearMap.pi_apply,id_apply] using env_sum k e t

variable (R B) in
def centralD (n : ℕ) : RelWord k R B (n+1) →ₗ[C] RelWord k R B n where
  toFun := relD k R B n
  map_add' := map_add _
  map_smul' c x := map_smul (relD k R B n) (outside k R B c) x

include e in
/-- Flatness gives exactness after extending the R-bar resolution by Bᵉ.
Its augmentation term R ⊗_R R uses the two regular outside factors. -/
theorem exact_extension (n : ℕ) :
    Function.Exact ((centralD k R R (n+1)).lTensor T) ((centralD k R R n).lTensor T) := by
  let _ := env_flat k e
  apply Module.Flat.lTensor_exact
  rw [LinearMap.exact_iff]
  apply SetLike.ext
  intro x
  exact SetLike.ext_iff.mp (exact_relative k (Basis.singleton Unit R) n).symm x

end Divisibility.InvariantHomology.Outside
