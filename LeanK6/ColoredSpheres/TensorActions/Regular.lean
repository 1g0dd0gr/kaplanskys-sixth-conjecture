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

public import LeanK6.ColoredSpheres.TensorActions.Diagonal
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! §3.2. The normalized regular trace of a Hopf algebra with involutive
antipode in characteristic zero. It is invariant, and its tensor powers
are the normalized regular traces of the tensor powers. A nonzero
idempotent has a nonzero trace. -/
noncomputable section
open TensorProduct Coalgebra HopfAlgebra LeanK6.RegularTrace
namespace LeanK6.PeriodMaps.Tensor
universe u
variable {k : Type u} [Field k] [CharZero k] {D : Type u} [Ring D] [HopfAlgebra k D]
  [Module.Finite k D]

variable (k D) in
/-- The normalized regular trace. -/
def haar : D →ₗ[k] k := (Module.finrank k D : k)⁻¹ • reg k D

variable (k D) in
theorem dim_ne_zero : (Module.finrank k D : k) ≠ 0 := by
  have : Nontrivial D := (Bialgebra.counitAlgHom k D).toRingHom.domain_nontrivial
  exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := k) (M := D)).ne'

theorem haar_reg (d : D) : (Module.finrank k D : k)*haar k D d = reg k D d := by
  rw [haar,LinearMap.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ (dim_ne_zero k D)]

theorem haar_spec (hs : Function.Involutive (antipode k (A := D))) : InvariantIntegral (haar k D) where
  one := by
    rw [haar,LinearMap.smul_apply,smul_eq_mul]
    change _*LinearMap.trace k D (Algebra.lmul k D 1) = 1
    rw [map_one,LinearMap.trace_one,inv_mul_cancel₀ (dim_ne_zero k D)]
  comm x y := by
    rw [haar,LinearMap.smul_apply,LinearMap.smul_apply,reg_comm]
  move x := by
    have sq : TraceBounds.AntipodeTrace.square k (H := D) = LinearMap.id := LinearMap.ext hs
    have e : TraceBounds.AntipodeTrace.dualTrace k (H := D) = reg k D := by
      apply LinearMap.ext
      intro d
      rw [TraceBounds.AntipodeTrace.dualTrace_apply,sq]
      rfl
    have := TraceBounds.AntipodeTrace.dualTrace_move (K := k) x
    rw [e,TraceBounds.Coregular.move_apply _ (ℛ k x)] at this
    rw [← (ℛ k x).eq,map_sum,map_sum,haar,LinearMap.smul_apply,smul_assoc,← this,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,LinearMap.smul_apply,smul_assoc]

theorem full_reg (m : ℕ) (x : Pow k D m) :
    ((Module.finrank k D : k)^m)*full (haar k D) m x = reg k (Pow k D m) x := by
  induction m with
  | zero =>
    change k at x
    change ((Module.finrank k D : k)^0)*x = LinearMap.trace k k (Algebra.lmul k k x)
    have e : Algebra.lmul k k x = x • (1 : Module.End k k) := LinearMap.ext fun _ => rfl
    rw [pow_zero,one_mul,e,map_smul,LinearMap.trace_one,Module.finrank_self,Nat.cast_one,
      smul_eq_mul,mul_one]
  | succ m ih =>
    induction x using cons_induction with
    | add x y hx hy => rw [map_add,mul_add,hx,hy,map_add]
    | tmul d b =>
      have e : (Algebra.lmul k (Pow k D (m+1)) (cons d b)) =
          TensorProduct.map (Algebra.lmul k D d) (Algebra.lmul k (Pow k D m) b) :=
        linear_ext fun a c => cons_mul d a b c
      change _ = LinearMap.trace k (Pow k D (m+1)) (Algebra.lmul k (Pow k D (m+1)) (cons d b))
      rw [e]
      refine Eq.trans ?_ (LinearMap.trace_tensorProduct' (R := k) (M := D) (N := Pow k D m) _ _).symm
      change _ = reg k D d*reg k (Pow k D m) b
      rw [← ih,← haar_reg,full_cons,pow_succ]
      ring

theorem full_idempotent {m : ℕ} (u : Pow k D m) (hu : u*u = u) (h : full (haar k D) m u = 0) :
    u = 0 := by
  by_contra ne
  refine reg_idempotent_ne_zero k u ne hu ?_
  rw [← full_reg,h,mul_zero]
end LeanK6.PeriodMaps.Tensor
end
