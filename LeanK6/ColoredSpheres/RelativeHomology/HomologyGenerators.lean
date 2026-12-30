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

public import LeanK6.ColoredSpheres.RelativeHomology.ClassLift
public import LeanK6.ColoredSpheres.RelativeHomology.Class
public import LeanK6.ColoredSpheres.RelativeHomology.Generators

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
The degree shift on cycle representatives under multiplication by a homogeneous
element of the invariant ring.
-/
noncomputable section
open Module LinearMap TensorProduct
namespace LeanK6.PeriodMaps.Selection
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.ColoredSpheres.Bar FourFaces Unpack
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 460000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3600
universe u v w
variable {k : Type u} {J : Type v} [Field k] [CharZero k] [Ring J] [HopfAlgebra k J]
variable {I : Type w} [DecidableEq I] [Fintype I] (C : I → Label k J)
  (T : LeanK6.ColoredSpheres.Braid.Crossing k J)
local notation "B" => DiskAlg C T
variable (R : Type (max u w)) [CommRing R] [Algebra k R]
  [Algebra R (DiskAlg C T)] [IsScalarTower k R (DiskAlg C T)]
attribute [local instance low] coeffCommutes tensModule
local notation "a₀" => algebraMap R (DiskAlg C T)
local notation "CY" => targetCycles k B 3
local notation "Q₃" => toClass k R B
local notation "HH" => targetHH k R B 3

theorem scalarDegree.shift (α β : I → ℕ) (x : R) (hx : scalarDegree C T R α x)
    (z : CY) (hz : concentrated C T β z.val) :
    concentrated C T (α+β) (multiplyCycle k R B x z).val := by
  intro t
  rw [multiplyCycle_val]
  rw [synchronized_smul _ x _ (hx.test C T R α x t),hz t,weight_add,mul_smul,
    smul_assoc,smul_comm x]

end LeanK6.PeriodMaps.Selection

