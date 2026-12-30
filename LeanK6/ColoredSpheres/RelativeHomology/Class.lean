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

public import LeanK6.ColoredSpheres.RelativeHomology.Spanned
public import LeanK6.ColoredSpheres.RelativeHomology.SyncScalar
public import LeanK6.ColoredSpheres.RelativeHomology.Concentrated
public import LeanK6.ColoredSpheres.RelativeHomology.High

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
Synchronized scales commute with the two adjacent boundaries. The corresponding degree
selectors therefore act on third bar homology.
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

def cyclePart (α : I → ℕ) : Module.End k (targetCycles k B 3) :=
  ((take (chains C T 2) α).comp (targetCycles k B 3).subtype).codRestrict _ (by
    intro z
    have hz : tens k B (differential k B 3) z.val = 0 := z.property
    rw [mem_ker,comp_apply,Submodule.subtype_apply,take_boundary C T α 1 z.val,hz,map_zero])

def classPart (α : I → ℕ) : Module.End k ((targetCycles k B 3) ⧸ targetBound k B 3) :=
  (targetBound k B 3).mapQ (targetBound k B 3) (cyclePart C T α) (by
    intro z hz
    change z.val ∈ range (tens k B (differential k B 4)) at hz
    change take (chains C T 2) α z.val ∈ range (tens k B (differential k B 4))
    obtain ⟨y,hy⟩ := hz
    exact ⟨take (chains C T 3) α y, (take_boundary C T α 2 y).trans (congrArg _ hy)⟩)

theorem cyclePart_val (α : I → ℕ) (z : targetCycles k B 3) :
    (cyclePart C T α z).val = take (chains C T 2) α z.val := rfl

theorem cyclePart_homogeneous (α : I → ℕ) (z : targetCycles k B 3) :
    concentrated C T α (cyclePart C T α z).val := take_mem (chains C T 2) α z.val

theorem classPart_mk (α : I → ℕ) (z : targetCycles k B 3) :
    classPart C T α ((targetBound k B 3).mkQ z) =
    (targetBound k B 3).mkQ (cyclePart C T α z) := rfl

open scoped Classical in
theorem classPart_eval (α β : I → ℕ) (z : targetCycles k B 3)
    (hz : concentrated C T β z.val) :
    classPart C T α ((targetBound k B 3).mkQ z) =
      if α = β then (targetBound k B 3).mkQ z else 0 := by
  rw [classPart_mk]
  split
  · next h =>
    subst β
    exact congrArg (targetBound k B 3).mkQ
      (Subtype.ext (take_eq (chains C T 2) α z.val hz))
  · next h =>
    have e : cyclePart C T α z = 0 := Subtype.ext (take_ne (chains C T 2) α z.val h hz)
    rw [e,map_zero]

theorem cyclePart_sum (z : targetCycles k B 3) :
    ∃ s : Finset (I → ℕ), ∑ α ∈ s, cyclePart C T α z = z := by
  obtain ⟨s,hs⟩ := Spanned.expansion _ (spanned_chains C T 2) z.val
  refine ⟨s,Subtype.ext ?_⟩
  change (targetCycles k B 3).subtype (∑ α ∈ s, cyclePart C T α z) = z.val
  rw [map_sum]
  exact hs s (Finset.Subset.refl s)

variable (R : Type (max u w)) [CommRing R] [Algebra k R]
  [Algebra R (DiskAlg C T)] [IsScalarTower k R (DiskAlg C T)]
attribute [local instance low] coeffCommutes tensModule
local notation "a₀" => algebraMap R (DiskAlg C T)

def hhPart (α : I → ℕ) : Module.End k (targetHH k R B 3) := classPart C T α

theorem hh_covered {A : Type (max u w)} [Ring A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
    (z : targetCycles k A 3)
    (h : ((targetBound k A 3).mkQ z : targetHH k R A 3) ∈ range (centralMap k R A 3)) :
    Covered k A R z.val := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨v,rfl⟩ := (sourceBound k R A 3).mkQ_surjective w
  change (targetBound k A 3).mkQ (cycles k R A 3 v) = (targetBound k A 3).mkQ z at hw
  exact ⟨v.val,(Submodule.Quotient.eq (targetBound k A 3)).mp hw.symm⟩

end LeanK6.PeriodMaps.Selection

