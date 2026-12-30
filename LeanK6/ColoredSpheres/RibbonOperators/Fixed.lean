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

public import LeanK6.ColoredSpheres.RibbonOperators.Generator
public import LeanK6.ColoredSpheres.RibbonOperators.DiskBraid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # The disk's central algebra of invariant coefficients -/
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
local notation "χ" => diskAct C T

theorem invariant_left {x : B} (hx : x ∈ invSpace χ) (g : J) (y : B) :
    χ g (x*y) = x * χ g y := by
  have h := congrArg (acts χ y) (sum_counit_smul (ℛ k g))
  simp only [map_sum,map_smul,acts_apply] at h
  rw [disk_compat C T g]
  simp only [hx _,smul_mul_assoc,← mul_smul_comm,← Finset.mul_sum]
  rw [h]

def fixedSub : Subalgebra k B where
  carrier := invSpace χ
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  one_mem' := diskAct_one C T
  mul_mem' := by
    intro x y hx hy g
    rw [invariant_left C T hx,show χ g y = counit (R:=k) g • y from hy g,mul_smul_comm]
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    exact (invSpace χ).smul_mem c (diskAct_one C T)

theorem fixed_exists :
    ∃ (R : Type (max u w)) (_ : CommRing R) (_ : Algebra k R) (_ : Algebra R B)
      (_ : IsScalarTower k R B), (∀ r : R, algebraMap R B r ∈ invSpace χ) ∧
      (∀ x ∈ invSpace χ, ∃ r : R, algebraMap R B r = x) ∧
      Function.Injective (algebraMap R B) := by
  let R := fixedSub C T
  letI : CommRing R := { (inferInstance : Ring R) with
    mul_comm := fun x y => Subtype.ext (disk_commutative C T x.property y.val) }
  letI : Algebra R (B) := R.val.toRingHom.toAlgebra'
    (fun r y => disk_commutative C T r.property y)
  letI : IsScalarTower k R (B) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨R,inferInstance,inferInstance,inferInstance,inferInstance,fun r => r.property,
    fun x hx => ⟨⟨x,hx⟩,rfl⟩,Subtype.val_injective⟩

end RibbonOperators
end LeanK6.ColoredSpheres.Braid


