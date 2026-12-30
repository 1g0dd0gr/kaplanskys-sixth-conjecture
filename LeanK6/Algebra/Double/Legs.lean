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

public import LeanK6.Algebra.Double.Pairs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Checking Hopf identities on one family of generators
-/
noncomputable section
namespace LeanK6.Power.Half.Double
open Module LeanK6.GroundField
open scoped TensorProduct

variable {K ι B : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [Ring B] [Algebra K B]

structure Leg (ι K : Type*) where
  m : ι → ι → ι → K
  u : ι → K
  d : ι → ι → ι → K
  e : ι → K
  s : ι → ι → K

namespace Leg

structure Laws (L : Leg ι K) : Prop where
  coass : ∀ i a b c, (∑ u, L.d i u c * L.d u a b) = ∑ v, L.d i a v * L.d v b c
  cl : ∀ i a, (∑ u, L.d i u a * L.e u) = if i = a then 1 else 0
  cr : ∀ i a, (∑ v, L.d i a v * L.e v) = if i = a then 1 else 0
  sl : ∀ i r, (∑ a, ∑ c, ∑ j, L.d i a c * L.s a j * L.m j c r) = L.e i * L.u r
  sr : ∀ i r, (∑ a, ∑ c, ∑ j, L.d i a c * L.s c j * L.m a j r) = L.e i * L.u r
  sq : ∀ i r, (∑ a, L.s i a * L.s a r) = if i = r then 1 else 0

structure Model (L : Leg ι K) (D : B →ₐ[K] B ⊗[K] B) (E : B →ₐ[K] K)
    (S : B →ₗ[K] B) (g : ι → B) : Prop where
  mul : ∀ i j, g i * g j = ∑ k, L.m i j k • g k
  unit : ∑ i, L.u i • g i = 1
  delta : ∀ i, D (g i) = ∑ a, ∑ c, L.d i a c • (g a ⊗ₜ[K] g c)
  eps : ∀ i, E (g i) = L.e i
  anti : ∀ i, S (g i) = ∑ a, L.s i a • g a

namespace Model
variable {L : Leg ι K} {D : B →ₐ[K] B ⊗[K] B} {E : B →ₐ[K] K}
    {S : B →ₗ[K] B} {g : ι → B} (M : Model L D E S g) (hL : L.Laws)

omit [DecidableEq ι] in
private theorem rotate {X : Type*} [AddCommMonoid X] (P : ι → ι → ι → ι → X) :
    (∑ a, ∑ c, ∑ j, ∑ r, P a c j r) =
    ∑ r, ∑ a, ∑ c, ∑ j, P a c j r := by
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

include M hL
theorem coass (i : ι) :
    TensorProduct.assoc K B B B ((D.toLinearMap.rTensor B) (D (g i))) =
      (D.toLinearMap.lTensor B) (D (g i)) := by
  simp only [M.delta,map_sum,map_smul,LinearMap.rTensor_tmul,LinearMap.lTensor_tmul,
    AlgHom.toLinearMap_apply,TensorProduct.sum_tmul,TensorProduct.tmul_sum,
    ← TensorProduct.smul_tmul',TensorProduct.tmul_smul,TensorProduct.assoc_tmul,
    Finset.smul_sum,smul_smul]
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2,c]
    rw [Finset.sum_comm]
    enter [2,a]
    rw [Finset.sum_comm]
  conv_rhs =>
    enter [2,a]
    rw [Finset.sum_comm]
    enter [2,d]
    rw [Finset.sum_comm]
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2,a]
    rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,hL.coass]

theorem leftCounit (i : ι) :
    E.toLinearMap.rTensor B (D (g i)) = (1:K) ⊗ₜ[K] g i := by
  simp only [M.delta,map_sum,map_smul,LinearMap.rTensor_tmul,AlgHom.toLinearMap_apply,M.eps]
  rw [Finset.sum_comm]
  have h (a c : ι) : L.e a ⊗ₜ[K] g c = L.e a • ((1:K) ⊗ₜ[K] g c) := by
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  simp [h,smul_smul,← Finset.sum_smul,hL.cl,ite_smul]

theorem rightCounit (i : ι) :
    E.toLinearMap.lTensor B (D (g i)) = g i ⊗ₜ[K] (1:K) := by
  simp only [M.delta,map_sum,map_smul,LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply,M.eps]
  have h (a c : ι) : g a ⊗ₜ[K] L.e c = L.e c • (g a ⊗ₜ[K] (1:K)) := by
    rw [← TensorProduct.tmul_smul,smul_eq_mul,mul_one]
  simp [h,smul_smul,← Finset.sum_smul,hL.cr,ite_smul]

theorem leftAntipode (i : ι) :
    LinearMap.mul' K B (S.rTensor B (D (g i))) = algebraMap K B (E (g i)) := by
  simp only [M.delta,M.eps,map_sum,map_smul,LinearMap.rTensor_tmul,LinearMap.mul'_apply,
    M.anti,Finset.sum_mul,smul_mul_assoc,M.mul,Finset.smul_sum,smul_smul,← mul_assoc]
  rw [rotate]
  simp only [← Finset.sum_smul,hL.sl]
  rw [Algebra.algebraMap_eq_smul_one,← M.unit,Finset.smul_sum]
  simp only [smul_smul]

theorem rightAntipode (i : ι) :
    LinearMap.mul' K B (S.lTensor B (D (g i))) = algebraMap K B (E (g i)) := by
  simp only [M.delta,M.eps,map_sum,map_smul,LinearMap.lTensor_tmul,LinearMap.mul'_apply,
    M.anti,Finset.mul_sum,mul_smul_comm,M.mul,Finset.smul_sum,smul_smul,← mul_assoc]
  rw [rotate]
  simp only [← Finset.sum_smul,hL.sr]
  rw [Algebra.algebraMap_eq_smul_one,← M.unit,Finset.smul_sum]
  simp only [smul_smul]

theorem invol (i : ι) : S (S (g i)) = g i := by
  simp only [M.anti,map_sum,map_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul,hL.sq,ite_smul]

end Model
end Leg
end LeanK6.Power.Half.Double
