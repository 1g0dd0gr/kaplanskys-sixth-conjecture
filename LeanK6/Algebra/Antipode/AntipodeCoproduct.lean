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

public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.SimpleModule.Basic

public section

/-!
# Anti-comultiplicativity of the antipode

We use uniqueness of convolution inverse, applied to the comultiplication
as the convolution of the two inclusions into the tensor product.
-/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.RegularTrace

variable {k J A : Type*} [Field k] [Ring J] [HopfAlgebra k J] [Ring A] [Algebra k A]

@[expose] def conv (f g : J →ₗ[k] A) : J →ₗ[k] A :=
  (LinearMap.mul' k A).comp ((TensorProduct.map f g).comp comul)

@[expose] def convUnit : J →ₗ[k] A := (Algebra.linearMap k A).comp counit

theorem conv_apply (f g : J →ₗ[k] A) (x : J) :
    conv f g x = ∑ i ∈ (ℛ k x).index, f ((ℛ k x).left i) * g ((ℛ k x).right i) := by
  simp only [conv,LinearMap.comp_apply,← (ℛ k x).eq,map_sum,TensorProduct.map_tmul,
    LinearMap.mul'_apply]

theorem conv_assoc (f g h : J →ₗ[k] A) :
    conv (conv f g) h = conv f (conv g h) := by
  ext x
  let r := ℛ k x
  have he := congrArg ((LinearMap.mul' k A).comp
    (TensorProduct.map f ((LinearMap.mul' k A).comp (TensorProduct.map g h))))
    (sum_tmul_tmul_eq r (fun i => ℛ k (r.left i)) (fun i => ℛ k (r.right i)))
  simp only [map_sum,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.mul'_apply] at he
  simp only [conv_apply,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact he

theorem convUnit_left (f : J →ₗ[k] A) : conv convUnit f = f := by
  ext x
  rw [conv_apply]
  simp only [convUnit,LinearMap.comp_apply,Algebra.linearMap_apply,← Algebra.smul_def,
    ← map_smul, ← map_sum, sum_counit_smul]

theorem convUnit_right (f : J →ₗ[k] A) : conv f convUnit = f := by
  ext x
  let r := ℛ k x
  have hc : ∑ i ∈ r.index, counit (R := k) (r.right i) • r.left i = x := by
    simpa only [map_sum,TensorProduct.rid_tmul,one_smul] using
      congrArg (TensorProduct.rid k J) (sum_tmul_counit_eq r)
  rw [conv_apply]
  simp only [convUnit,LinearMap.comp_apply,Algebra.linearMap_apply,← Algebra.commutes,← Algebra.smul_def,
    ← map_smul, ← map_sum]
  exact congrArg f hc

theorem conv_antipode_left (f : J →ₐ[k] A) :
    conv (f.toLinearMap.comp (antipode k)) f.toLinearMap = convUnit := by
  ext x
  rw [conv_apply]
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,← map_mul,← map_sum,
    sum_antipode_mul_eq_algebraMap_counit,AlgHom.commutes]
  rfl

theorem conv_antipode_right (f : J →ₐ[k] A) :
    conv f.toLinearMap (f.toLinearMap.comp (antipode k)) = convUnit := by
  ext x
  rw [conv_apply]
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,← map_mul,← map_sum,
    sum_mul_antipode_eq_algebraMap_counit,AlgHom.commutes]
  rfl

theorem antipode_comul (k : Type*) [Field k] {J : Type*} [Ring J] [HopfAlgebra k J]
    (x : J) : comul (R := k) (antipode k x) = ∑ i ∈ (ℛ k x).index,
      antipode k ((ℛ k x).right i) ⊗ₜ[k] antipode k ((ℛ k x).left i) := by
  let l : J →ₐ[k] J ⊗[k] J := Algebra.TensorProduct.includeLeft
  let r : J →ₐ[k] J ⊗[k] J := Algebra.TensorProduct.includeRight
  let d := Bialgebra.comulAlgHom k J
  let s := antipode k (A := J)
  have hd : d.toLinearMap = conv l.toLinearMap r.toLinearMap := by
    ext y
    rw [conv_apply]
    simp only [l,r,AlgHom.toLinearMap_apply,Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,
      one_mul,mul_one]
    exact (ℛ k y).eq.symm
  let t := conv (r.toLinearMap.comp s) (l.toLinearMap.comp s)
  have hdt : conv d.toLinearMap t = convUnit := by
    unfold t
    rw [hd, conv_assoc, ← conv_assoc r.toLinearMap, conv_antipode_right r,
      convUnit_left,conv_antipode_right]
  have h : d.toLinearMap.comp s = t := by
    rw [← convUnit_right (d.toLinearMap.comp s),← hdt,← conv_assoc,
      conv_antipode_left d,convUnit_left]
  change (d.toLinearMap.comp s) x = _
  rw [h]
  simp only [t,s,r,l,conv_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    Algebra.TensorProduct.includeLeft_apply,Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]

/-- Tensor cancellation in Sweedler notation:
    h₁₁ ⊗ h₁₂ S(h₂) = h ⊗ 1. -/
theorem tensor_cancel {h : J} (r : Repr k h (J × J)) :
    ∑ i ∈ r.index, ∑ j ∈ (ℛ k (r.left i)).index,
      (ℛ k (r.left i)).left j ⊗ₜ[k]
        ((ℛ k (r.left i)).right j * antipode k (r.right i)) =
      h ⊗ₜ[k] (1:J) := by
  let M : J ⊗[k] J →ₗ[k] J := (LinearMap.mul' k J).comp ((antipode k).lTensor J)
  have he := congrArg (M.lTensor J)
    (sum_tmul_tmul_eq r (fun i => ℛ k (r.left i)) (fun i => ℛ k (r.right i)))
  simp only [M,map_sum,LinearMap.lTensor_tmul,LinearMap.comp_apply,LinearMap.mul'_apply] at he
  rw [he]
  simp only [← TensorProduct.tmul_sum, sum_mul_antipode_eq_algebraMap_counit]
  simpa only [map_sum,LinearMap.lTensor_tmul, Algebra.linearMap_apply,map_one]
    using congrArg ((Algebra.linearMap k J).lTensor J) (sum_tmul_counit_eq r)

/-- Cancellation of convolution on the right by the identity. -/
theorem conv_cancel (f : J →ₗ[k] J) (b : J)
    (hf : ∀ x : J, ∑ i ∈ (ℛ k x).index, f ((ℛ k x).left i) * (ℛ k x).right i =
      counit (R := k) x • b)
    (x : J) : f x = b * antipode k x := by
  let r := ℛ k x
  have he := congrArg ((LinearMap.mul' k J).comp (f.rTensor J)) (tensor_cancel r)
  simp only [map_sum,LinearMap.comp_apply, LinearMap.rTensor_tmul,
    LinearMap.mul'_apply, mul_one] at he
  rw [← he]
  simp only [← mul_assoc, ← Finset.sum_mul, hf, Algebra.smul_mul_assoc,
    ← Algebra.mul_smul_comm, ← Finset.mul_sum, ← map_smul, ← map_sum, sum_counit_smul]

/-- Anti-multiplicativity from the Hopf algebra axioms. -/
theorem antipode_product (k : Type*) [Field k] {J : Type*} [Ring J] [HopfAlgebra k J]
    (x y : J) : antipode k (x*y) = antipode k y * antipode k x := by
  let f := (antipode k).comp (LinearMap.mulRight k y)
  apply conv_cancel f (antipode k y) _ x
  intro a
  let r := ℛ k a
  let g : J →ₗ[k] J := ∑ i ∈ r.index, (LinearMap.mulRight k (r.right i)).comp
      ((antipode k).comp (LinearMap.mulLeft k (r.left i)))
  have hg (u : J) : g u = ∑ i ∈ r.index, antipode k (r.left i * u) * r.right i := by
    simp only [g,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply]
  have hc (u : J) :
      ∑ j ∈ (ℛ k u).index, g ((ℛ k u).left j) * (ℛ k u).right j =
      counit (R := k) u • (counit (R := k) a • (1:J)) := by
    let s := ℛ k u
    have he := mul_antipode_rTensor_comul_apply (R := k) (a*u)
    rw [Bialgebra.comul_mul,←r.eq,←s.eq, Bialgebra.counit_mul, mul_comm (counit a)] at he
    simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
      map_sum,LinearMap.rTensor_tmul,LinearMap.mul'_apply] at he
    rw [map_mul (algebraMap k J)] at he
    simp only [hg,Finset.sum_mul,mul_assoc, Algebra.smul_def,mul_one]
    exact he
  have h := conv_cancel g _ hc y
  rw [hg,Algebra.smul_mul_assoc,one_mul] at h
  exact h

theorem reverse_cancel {x : J} (r : Repr k x (J × J)) (hs : Function.Involutive (antipode k (A := J))) :
    ∑ i ∈ r.index, antipode k (r.right i) * r.left i = counit (R := k) x • (1:J) := by
  have h := congrArg (antipode k) (sum_antipode_mul_eq_smul r)
  simpa only [map_sum,antipode_product k,hs _,map_smul,antipode_one] using h

/-- Existence of a normalized left integral, from semisimplicity. -/
theorem normalized_integral (k J : Type*) [Field k] [Ring J] [HopfAlgebra k J]
    [IsSemisimpleRing J] :
    ∃ e : J, counit (R := k) e = 1 ∧ ∀ h : J, h*e = counit (R := k) h • e := by
  let ε := Bialgebra.counitAlgHom k J
  let I : Ideal J := RingHom.ker ε.toRingHom
  obtain ⟨U,hU⟩ := exists_isCompl I
  have h1 : (1:J) ∈ I ⊔ U := by rw [hU.sup_eq_top]; trivial
  obtain ⟨a,ha,e,he,hae⟩ := Submodule.mem_sup.mp h1
  have hε : ε e = 1 := by
    have h := congrArg ε hae
    rw [map_add, show ε a = 0 from ha, zero_add, map_one] at h
    exact h
  refine ⟨e,hε,?_⟩
  intro h
  change h*e = ε h • e
  rw [Algebra.smul_def]
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp hU.disjoint
  · change ε (h*e - algebraMap k J (ε h)*e) = 0
    rw [map_sub,map_mul,map_mul,AlgHom.commutes,Algebra.algebraMap_self,RingHom.id_apply,sub_self]
  · exact U.sub_mem (U.mul_mem_left _ he) (U.mul_mem_left _ he)

/-- Ordinary regular trace for an associative algebra over R. -/
@[expose] def reg (R : Type*) [CommRing R] (A : Type*) [Ring A] [Algebra R A] : A →ₗ[R] R :=
  (LinearMap.trace R A).comp (Algebra.lmul R A).toLinearMap

theorem reg_comm (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A] (a b : A) :
    reg R A (a*b) = reg R A (b*a) := by
  change LinearMap.trace R A (Algebra.lmul R A (a*b)) =
    LinearMap.trace R A (Algebra.lmul R A (b*a))
  rw [map_mul (Algebra.lmul R A), map_mul (Algebra.lmul R A) b a, LinearMap.trace_mul_comm]

end LeanK6.RegularTrace
