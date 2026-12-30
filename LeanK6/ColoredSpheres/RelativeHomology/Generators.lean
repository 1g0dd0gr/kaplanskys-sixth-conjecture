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

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Finite homogeneous generators of the invariant algebra are obtained
by projecting an arbitrary finite generating set. Invariance is transported
from the same algebra action as on the disk. -/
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

def scalarDegree (α : I → ℕ) (x : R) : Prop := a₀ x ∈ fiber (letters C T) α

theorem scalarDegree.test (α : I → ℕ) (x : R) (h : scalarDegree C T R α x) (t : I → k) :
    scale C T t (a₀ x) = a₀ (RibbonOperators.weight t α • x) := by
  rw [show scale C T t (a₀ x) = RibbonOperators.weight t α • a₀ x from h t]
  exact (map_smul (IsScalarTower.toAlgHom k R B) (RibbonOperators.weight t α) x).symm

theorem generators [Algebra.FiniteType k R]
    (hinv : ∀ r : R, a₀ r ∈ invSpace (diskAct C T))
    (hall : ∀ x ∈ invSpace (diskAct C T), ∃ r : R, a₀ r = x)
    (hinj : Function.Injective a₀) :
    ∃ (ι : Type (max u w)) (_ : Fintype ι) (x : ι → R) (d : ι → I → ℕ),
      Algebra.adjoin k (Set.range x) = ⊤ ∧ ∀ i, scalarDegree C T R (d i) (x i) := by
  classical
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R:=k) (A:=R)
  choose W hW using fun i : ↥s => Spanned.expansion _ (spanned_letters C T) (a₀ i.val)
  let ι := Σ i : ↥s, ↥(W i)
  choose x hx using fun i : ι => hall _
    (take_fixed C T i.2.val (a₀ i.1.val) (hinv i.1.val))
  refine ⟨ι,inferInstance,x,fun i => i.2.val,?_,?_⟩
  · apply eq_top_iff.mpr
    rw [← hs]
    apply Algebra.adjoin_le
    intro z hz
    let i : ↥s := ⟨z,hz⟩
    have he : ∑ j : ↥(W i), x ⟨i,j⟩ = z := by
      apply hinj
      rw [map_sum]
      simp only [hx]
      exact (Finset.sum_attach (W i) (fun β => take (letters C T) β (a₀ i.val))).trans
        (hW i (W i) (Finset.Subset.refl _))
    rw [← he]
    exact Subalgebra.sum_mem _ fun j _ => Algebra.subset_adjoin ⟨⟨i,j⟩,rfl⟩
  · intro i
    rw [scalarDegree,hx]
    exact take_mem _ _ _

end LeanK6.PeriodMaps.Selection

