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

public import LeanK6.ColoredSpheres.RibbonOperators.Hexagon
public import LeanK6.ColoredSpheres.RibbonOperators.Split
public import Mathlib.RingTheory.TensorProduct.Finite

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Ordinary colored ribbon tensor words and invariant vectors -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]

structure Label (k : Type u) (J : Type v) [Field k] [Ring J] [HopfAlgebra k J] where
  X : Type u
  [group : AddCommGroup X]
  [space : Module k X]
  [finite : Module.Finite k X]
  act : J →ₐ[k] Module.End k X

attribute [instance] Label.group Label.space Label.finite

def tensor (x y : Label k J) : Label k J where
  X := x.X ⊗[k] y.X
  act := pair x.act y.act

def trivial : J →ₐ[k] Module.End k k :=
  (Algebra.lmul k k).comp (Bialgebra.counitAlgHom k J)

theorem trivial_apply (h : J) (x : k) : trivial h x = counit (R:=k) h * x := rfl

def unit (k : Type u) (J : Type v) [Field k] [Ring J] [HopfAlgebra k J] : Label k J where
  X := k
  act := trivial

variable {I : Type w} (C : I → Label k J) {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
  (T : Crossing k J)

def letter (i : Fin n) : Label k J where
  X := Fin (d i) → k
  act := simple e i

def wordOf : List I → Label k J
  | [] => unit k J
  | i :: p => tensor (C i) (wordOf p)

abbrev word (p : List (Fin n)) : Label k J := wordOf (letter e) p

variable {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (a : J →ₐ[k] Module.End k X) (b : J →ₐ[k] Module.End k Y)

def invSpace : Submodule k X where
  carrier := {x | ∀ g, a g x = counit (R:=k) g • x}
  zero_mem' := by intro g; rw [map_zero,smul_zero]
  add_mem' := by intro x y hx hy g; rw [map_add,hx g,hy g,smul_add]
  smul_mem' := by intro r x hx g; rw [map_smul,hx g,smul_comm]

theorem inv_apply (x : invSpace a) (g : J) : a g x.val = counit (R:=k) g • x.val := x.property g

def onInv (f : X →ₗ[k] Y) (h : Equivariant a b f) :
    invSpace a →ₗ[k] invSpace b :=
  (f.comp (invSpace a).subtype).codRestrict (invSpace b) (by
    intro x g
    change b g (f x.val) = counit (R:=k) g • f x.val
    rw [← h,inv_apply,map_smul])

theorem onInv_val (f : X →ₗ[k] Y) (h : Equivariant a b f) (x : invSpace a) :
    (onInv a b f h x).val = f x.val := rfl

def onInvEquiv (f : X ≃ₗ[k] Y) (h : Equivariant a b f.toLinearMap) :
    invSpace a ≃ₗ[k] invSpace b where
  toLinearMap := onInv a b f.toLinearMap h
  invFun := onInv b a f.symm.toLinearMap (equiv_symm a b f h)
  left_inv x := Subtype.ext (f.symm_apply_apply x.val)
  right_inv y := Subtype.ext (f.apply_symm_apply y.val)

theorem onInvEquiv_val (f : X ≃ₗ[k] Y) (h : Equivariant a b f.toLinearMap) (x : invSpace a) :
    (onInvEquiv a b f h x).val = f x.val := rfl

theorem equiv_lid : Equivariant (pair trivial a) a (TensorProduct.lid k X).toLinearMap := by
  intro g u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul x y =>
    let r := ℛ k g
    rw [pair_apply _ _ r, map_sum]
    have he := congrArg (acts a y) (sum_counit_smul r)
    simp only [map_sum,map_smul,acts_apply] at he
    simp only [LinearEquiv.coe_toLinearMap,TensorProduct.lid_tmul,trivial_apply,
      mul_comm _ x,mul_smul,map_smul]
    rw [← Finset.smul_sum,he]

end RibbonOperators
end LeanK6.ColoredSpheres.Braid

