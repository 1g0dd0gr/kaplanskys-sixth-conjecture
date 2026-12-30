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

public import LeanK6.ColoredSpheres.RibbonOperators.FuseBraid
public import LeanK6.ColoredSpheres.RelativeHomology.NormalizedAveraging

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Haar compression identifies invariant doubled coefficients with endomorphisms -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
local notation "S" => antipode k (A:=J)
local notation "D" => J ⊗[k] J
variable {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] (a : J →ₐ[k] Module.End k X)
  (b : J →ₐ[k] Module.End k Y) (c : J →ₐ[k] Module.End k Z) (T : Crossing k J)

open LeanK6.TraceBounds.AntipodeTrace

variable (E : Integral k J)

def doubleIntegral : Integral k (D) where
  e := E.e ⊗ₜ[k] E.e
  eps := by rw [TensorProduct.counit_tmul,E.eps,one_smul]
  left g := by
    induction g using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [add_mul,hx,hy,map_add,add_smul]
    | tmul x y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul,E.left,E.left,TensorProduct.counit_tmul,
        TensorProduct.smul_tmul_smul,smul_eq_mul,mul_comm]
  right g := by
    induction g using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [mul_add,hx,hy,map_add,add_smul]
    | tmul x y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul,E.right,E.right,TensorProduct.counit_tmul,
        TensorProduct.smul_tmul_smul,smul_eq_mul,mul_comm]

theorem extend_mem (F : Module.End k (invSpace a)) :
    (invSpace a).subtype.comp (F.comp (P E a)) ∈ invSpace (endAction a) := by
  intro g
  induction g using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,LinearMap.add_apply,hx,hy,map_add,add_smul]
  | tmul x y =>
    apply LinearMap.ext
    intro z
    rw [endAction_eval,LinearMap.smul_apply,TensorProduct.counit_tmul]
    simp only [LinearMap.comp_apply,Submodule.subtype_apply,LeanK6.ColoredSpheres.Braid.RibbonOperators.inv_apply,P_action,
      counit_antipode,map_smul,smul_eq_mul,mul_smul]

def compress (hs : Function.Involutive S) :
    invSpace (endAction a) ≃ₗ[k] Module.End k (invSpace a) where
  toFun F := (P E a).comp (F.val.comp (invSpace a).subtype)
  map_add' F G := by ext x; simp
  map_smul' r F := by ext x; simp
  invFun G := ⟨_,extend_mem a E G⟩
  left_inv F := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have h := LinearMap.congr_fun (LeanK6.ColoredSpheres.Braid.RibbonOperators.inv_apply (endAction a) F (E.e ⊗ₜ[k] S E.e)) x
    rw [endAction_eval,hs,TensorProduct.counit_tmul,counit_antipode,E.eps,one_smul,one_smul] at h
    exact h
  right_inv G := by
    apply LinearMap.ext
    intro x
    change P E a (G (P E a x.val)).val = G x
    rw [P_inv,P_inv]

theorem compress_val (hs : Function.Involutive S)
    (F : invSpace (endAction a)) (x : invSpace a) :
    compress a E hs F x = P E a (F.val x.val) := rfl

theorem compress_transport (hs : Function.Involutive S)
    (f : X ≃ₗ[k] Y) (hf : Equivariant a b f.toLinearMap)
    (F : invSpace (endAction a)) (G : invSpace (endAction b))
    (h : ∀ x, G.val (f x) = f (F.val x)) (x : invSpace a) :
    compress b E hs G (onInvEquiv a b f hf x) =
      onInvEquiv a b f hf (compress a E hs F x) := by
  rw [compress_val,onInvEquiv_val,h,compress_val]
  exact (LinearMap.congr_fun (natural E a b f.toLinearMap hf) (F.val x.val)).symm

end RibbonOperators
end LeanK6.ColoredSpheres.Braid

