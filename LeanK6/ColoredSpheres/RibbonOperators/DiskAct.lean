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

public import LeanK6.ColoredSpheres.RibbonOperators.DiskMul
public import LeanK6.ColoredSpheres.BarComplex.InvolutiveAction

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # The braided disk algebra carries the tensor action on every homogeneous word -/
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

open DirectSum
variable {I : Type w} [DecidableEq I] (C : I → Label k J) (T : Crossing k J)

local notation "U" => fun p => Label.X (wordOf C p)
local notation "α" => fun p => Label.act (wordOf C p)

local notation "B" => DiskAlg C T

instance diskRing : Ring B where
  __ := diskAdd C T
  one := diskUnit C T
  mul x y := diskProduct C T x y
  mul_assoc := diskProduct_assoc C T
  one_mul := diskProduct_unit C T
  mul_one := diskProduct_right C T
  mul_zero x := map_zero (diskProduct C T x)
  zero_mul x := by change diskProduct C T 0 x = 0; rw [map_zero,LinearMap.zero_apply]
  left_distrib x y z := map_add (diskProduct C T x) y z
  right_distrib x y z := LinearMap.congr_fun (map_add (diskProduct C T) x y) z

instance diskAlgebra : Algebra k B :=
  Algebra.ofModule (fun r x y => LinearMap.congr_fun (map_smul (diskProduct C T) r x) y)
    (fun r x y => map_smul (diskProduct C T x) r y)

theorem single_mul (p q : List I) (x : U p) (y : U q) :
    single C T p x * single C T q y = single C T (p++q) (joinOf C p q (x ⊗ₜ[k] y)) :=
  diskProduct_apply C T p q x y

theorem single_empty (x : k) : single C T [] x = algebraMap k (B) x := by
  change (single C T [] : k →ₗ[k] B) x = x • single C T [] (1:k)
  rw [← map_smul,smul_eq_mul,mul_one]

def diskOperator (g : J) : Module.End k B :=
  diskLift C T (fun p => (single C T p).comp ((α p) g)) (by
    intro p q f hf x
    rw [LinearMap.comp_apply,LinearMap.comp_apply]
    have h := hf.equiv g x
    simp only [LinearEquiv.coe_coe] at h
    rw [← h]
    exact single_move C T hf _)

theorem diskOperator_single (g : J) (p : List I) (x : U p) :
    diskOperator C T g (single C T p x) = single C T p ((α p) g x) := by
  rw [diskOperator,diskLift_single,LinearMap.comp_apply]

def diskAct : J →ₐ[k] Module.End k B where
  toFun := diskOperator C T
  map_zero' := by
    apply disk_ext C T
    intro p x
    rw [diskOperator_single,map_zero,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
  map_add' g h := by
    apply disk_ext C T
    intro p x
    simp only [diskOperator_single,map_add,LinearMap.add_apply]
  map_one' := by
    apply disk_ext C T
    intro p x
    simp only [diskOperator_single,map_one,one_apply_eq_self]
  map_mul' g h := by
    apply disk_ext C T
    intro p x
    simp only [mul_apply_eq_comp,diskOperator_single,map_mul]
  commutes' r := by
    apply disk_ext C T
    intro p x
    rw [diskOperator_single,AlgHom.commutes]
    change single C T p (r • x) = r • single C T p x
    rw [map_smul]

theorem single_equiv (p : List I) : Equivariant (α p) (diskAct C T) (single C T p) :=
  fun g x => (diskOperator_single C T g p x).symm

theorem diskAct_single (g : J) (p : List I) (x : U p) :
    diskAct C T g (single C T p x) = single C T p ((α p) g x) :=
  diskOperator_single C T g p x

theorem diskAct_one (g : J) : diskAct C T g 1 = counit (R:=k) g • (1:B) := by
  change diskAct C T g (single C T [] (1:k)) = _ • single C T [] (1:k)
  rw [diskAct_single,← map_smul]
  rfl

theorem disk_compat : MultActionCompat (diskAct C T) := by
  intro g x y
  induction x using disk_ind C T with
  | zero => simp
  | add x z hx hz => simp only [add_mul,map_add,hx,hz,Finset.sum_add_distrib]
  | of p x =>
    induction y using disk_ind C T with
    | zero => simp
    | add y z hy hz => simp only [mul_add,map_add,hy,hz,Finset.sum_add_distrib]
    | of q y =>
      have h := join_equiv C p q g (x ⊗ₜ[k] y)
      simp only [LinearEquiv.coe_coe] at h
      rw [single_mul,diskAct_single,← h,pair_apply _ _ (ℛ k g)]
      simp only [diskAct_single,single_mul,map_sum]

end RibbonOperators
end LeanK6.ColoredSpheres.Braid


