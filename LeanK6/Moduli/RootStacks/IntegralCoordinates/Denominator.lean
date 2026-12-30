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

public import LeanK6.Moduli.RootStacks.IntegralCoordinates.Total
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
noncomputable section

namespace LeanK6.Divisibility.RootAlgebra.Normalization

open scoped Classical

variable {R ι : Type} [CommRing R] [Fintype ι] (I : ι → Ideal R) (x : ι → R)
    (zero : ∀ i, x i ∈ I i)
    (sep : ∀ i j, i ≠ j → Ideal.Quotient.mk (I i) (x j) ∈ nonZeroDivisors (R ⧸ I i))

def branchProduct (i : ι) : R := ∏ j ∈ Finset.univ.erase i, x j

include zero in
theorem branchProduct_zero {i j : ι} (h : j ≠ i) :
    Ideal.Quotient.mk (I j) (branchProduct x i) = 0 := by
  rw [branchProduct,map_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,Finset.mem_univ j⟩)
    (Ideal.Quotient.eq_zero_iff_mem.mpr (zero j))

include sep in
theorem branchProduct_regular (i : ι) :
    Ideal.Quotient.mk (I i) (branchProduct x i) ∈ nonZeroDivisors (R ⧸ I i) := by
  rw [branchProduct,map_prod]
  exact prod_mem fun j hj => sep i j (Finset.mem_erase.mp hj).1.symm

def combine (u : ι → R) : Base I :=
  (toTotal I).rangeRestrict (∑ i, u i * branchProduct x i)

include zero in
theorem combine_apply (u : ι → R) (i : ι) :
    (combine I x u).val i = algebraMap (R ⧸ I i) _
      (Ideal.Quotient.mk (I i) (u i) * Ideal.Quotient.mk (I i) (branchProduct x i)) := by
  change toTotal I _ i = _
  rw [toTotal_apply,map_sum,Finset.sum_eq_single i,map_mul]
  · intro j _ hj
    rw [map_mul,branchProduct_zero I x zero hj.symm,mul_zero]
  · exact fun h => (h (Finset.mem_univ i)).elim

include zero sep in
theorem regular_branch (a : R)
    (ha : (toTotal I).rangeRestrict a ∈ nonZeroDivisors (Base I)) (i : ι) :
    Ideal.Quotient.mk (I i) a ∈ nonZeroDivisors (R ⧸ I i) := by
  refine mem_nonZeroDivisors_iff_left.mpr ?_
  intro y hy
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  have h : (toTotal I).rangeRestrict (b * branchProduct x i) = 0 := by
    apply mem_nonZeroDivisors_iff_left.mp ha
    apply Subtype.ext
    change toTotal I a * toTotal I (b * branchProduct x i) = 0
    rw [← map_mul,← mul_assoc]
    funext j
    rw [toTotal_apply,map_mul (Ideal.Quotient.mk _)]
    by_cases hji : j = i
    · subst j
      rw [map_mul (Ideal.Quotient.mk _),hy,zero_mul,map_zero]
      rfl
    · rw [branchProduct_zero I x zero hji,mul_zero,map_zero]
      rfl
  have he : toTotal I (b * branchProduct x i) i = 0 :=
    congrArg (fun t : Base I => t.val i) h
  rw [toTotal_apply,IsFractionRing.to_map_eq_zero_iff,map_mul] at he
  exact mem_nonZeroDivisors_iff_right.mp (branchProduct_regular I x sep i) _ he


end LeanK6.Divisibility.RootAlgebra.Normalization
end
