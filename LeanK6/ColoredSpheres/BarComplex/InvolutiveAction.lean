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

public import LeanK6.ColoredSpheres.BarComplex.Radical
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import LeanK6.Algebra.Antipode.AntipodeCoproduct

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# §3.2: stability under an involutive Hopf action

The antipode calculations are proved directly from the Mathlib Hopf axioms. For the
action, only compatibility with multiplication is used, not compatibility with the
unit.
-/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

export LeanK6.RegularTrace (tensor_cancel conv_cancel antipode_product reverse_cancel)

variable {A : Type*} [Ring A] [Algebra k A] (ρ : J →ₐ[k] Module.End k A)

/-- Equivariance of multiplication for the action ρ. -/
def MultActionCompat : Prop :=
  ∀ (h : J) (x y : A),
    ρ h (x * y) = ∑ i ∈ (ℛ k h).index, ρ ((ℛ k h).left i) x * ρ ((ℛ k h).right i) y

/-- The action on left multiplication operators is the adjoint
action on the endomorphism space, applied here to a vector. -/
theorem act_mul (hm : MultActionCompat ρ) {h : J} (r : Repr k h (J × J)) (x y : A) :
    ρ h x * y = ∑ i ∈ r.index, ρ (r.left i) (x * ρ (antipode k (r.right i)) y) := by
  let Φ := (LinearMap.mul' k A).comp
    (TensorProduct.map (ρ.toLinearMap.flip x) (ρ.toLinearMap.flip y))
  have he := congrArg Φ (tensor_cancel r)
  simp only [Φ,map_sum,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.mul'_apply,
    LinearMap.flip_apply,AlgHom.toLinearMap_apply,map_mul,mul_apply_eq_comp,map_one,
    one_apply_eq_self] at he
  refine he.symm.trans (Finset.sum_congr rfl ?_)
  intro i _
  exact (hm (r.left i) x (ρ (antipode k (r.right i)) y)).symm

/-- Conjugation identity for the left regular representation. -/
theorem act_left (hm : MultActionCompat ρ) {h : J} (r : Repr k h (J × J)) (x : A) :
    Algebra.lmul k A (ρ h x) = ∑ i ∈ r.index,
      (ρ (r.left i) * Algebra.lmul k A x) * ρ (antipode k (r.right i)) := by
  ext y
  simp only [LinearMap.sum_apply, mul_apply_eq_comp]
  exact act_mul ρ hm r x y

/-- Invariance of the regular trace under an involutive Hopf action. -/
theorem reg_invariant (hm : MultActionCompat ρ) (hs : Function.Involutive (antipode k (A := J)))
    (h : J) (x : A) : reg k A (ρ h x) = counit (R := k) h * reg k A x := by
  let r := ℛ k h
  let T := LinearMap.trace k A
  let X := Algebra.lmul k A x
  change T (Algebra.lmul k A (ρ h x)) = counit (R := k) h * T X
  rw [act_left ρ hm r, map_sum]
  calc
    _ = ∑ i ∈ r.index, T (ρ (antipode k (r.right i) * r.left i) * X) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul ρ, mul_assoc (ρ (antipode k _))]
      exact LinearMap.trace_mul_comm k _ _
    _ = _ := by
      rw [← map_sum, ← Finset.sum_mul, ← map_sum, reverse_cancel r hs, map_smul, map_one,
        smul_mul_assoc,one_mul, map_smul,smul_eq_mul]

theorem reg_covariant (hm : MultActionCompat ρ) (hs : Function.Involutive (antipode k (A := J)))
    (h : J) (x y : A) : reg k A (ρ h x * y) = reg k A (x * ρ (antipode k h) y) := by
  rw [act_mul ρ hm (ℛ k h),map_sum]
  simp only [reg_invariant ρ hm hs]
  let F := (reg k A).comp ((LinearMap.mulLeft k x).comp
    ((ρ.toLinearMap.flip y).comp (antipode k)))
  have he := congrArg F (sum_counit_smul (ℛ k h))
  rw [map_sum] at he
  simp only [map_smul,smul_eq_mul] at he
  exact he

theorem jacobson_stable [Module.Finite k A] [CharZero k] [IsAlgClosed k]
    (hm : MultActionCompat ρ) (hs : Function.Involutive (antipode k (A := J)))
    (h : J) {x : A} (hx : x ∈ Ring.jacobson A) : ρ h x ∈ Ring.jacobson A := by
  rw [jacobson_iff_reg k] at hx ⊢
  intro y
  rw [reg_comm, reg_covariant ρ hm hs, reg_comm, hx]

end LeanK6.ColoredSpheres

