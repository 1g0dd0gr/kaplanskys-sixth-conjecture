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

public import LeanK6.ColoredSpheres.RelativeHomology.HomologyGenerators
public import LeanK6.ColoredSpheres.RelativeHomology.Total
public import LeanK6.ColoredSpheres.RelativeHomology.ClassCriterion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
High-content surjectivity in degree three for the disk algebra follows from the
hypotheses on the invariant ring, finite generation and the local bar comparison.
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
open LeanK6.ColoredSpheres
variable (R : Type (max u w)) [CommRing R] [Algebra k R]
  [Algebra R (DiskAlg C T)] [IsScalarTower k R (DiskAlg C T)]
attribute [local instance low] coeffCommutes tensModule
local notation "a₀" => algebraMap R (DiskAlg C T)
local notation "CY" => targetCycles k B 3
local notation "Q₃" => toClass k R B
local notation "HH" => targetHH k R B 3

theorem high_local [Algebra.FiniteType k R] [Module.Finite R B]
    (hinv : ∀ r : R, a₀ r ∈ invSpace (diskAct C T))
    (hall : ∀ x ∈ invSpace (diskAct C T), ∃ r : R, a₀ r = x)
    (hinj : Function.Injective a₀)
    (hloc : ∀ (m : Ideal R) [m.IsMaximal] (x : R) (_ : x ∉ m) (α : I → ℕ),
      (∀ i, 0 < α i) → (∀ t, scale C T t (a₀ x) = RibbonOperators.weight t α • a₀ x) →
      Function.Surjective (LocalizedModule.map m.primeCompl (centralMap k R B 3))) :
    ∃ m, ∀ α : I → ℕ, (∀ i, m ≤ α i) → ∀ z : Chains k B 3,
      concentrated C T α z → tens k B (differential k B 3) z = 0 → Covered k B R z := by
  classical
  obtain ⟨ι,hι,x,d,hx,hd⟩ := generators C T R hinv hall hinj
  exact class_high k R B (concentrated C T) (cyclePart C T) (cyclePart_sum C T)
    (cyclePart_homogeneous C T) (classPart C T) (classPart_eval C T)
    (full C T R) (surj_away C T R hloc) x d hx
    (fun e he => Ideal.subset_span ⟨content d e,he,scalarDegree.mon C T R x d hd e⟩)
    (fun e β z hz => scalarDegree.shift C T R _ β _ (scalarDegree.mon C T R x d hd e) z hz)

end LeanK6.PeriodMaps.Selection

