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

public import LeanK6.Moduli.RootStacks.IntegralCoordinates.Denominator

@[expose] public section
noncomputable section

namespace LeanK6.Divisibility.RootAlgebra.Normalization

variable {R ι : Type} [CommRing R] [Fintype ι] (I : ι → Ideal R) (x : ι → R)
    (zero : ∀ i, x i ∈ I i)
    (sep : ∀ i j, i ≠ j → Ideal.Quotient.mk (I i) (x j) ∈ nonZeroDivisors (R ⧸ I i))

include zero sep

theorem regular_maps_to_unit (t : nonZeroDivisors (Base I)) :
    IsUnit (algebraMap (Base I) (Total I) t) := by
  rcases t with ⟨⟨_,a,rfl⟩,ha⟩
  change IsUnit (toTotal I a)
  refine Pi.isUnit_iff.mpr fun i => ?_
  rw [toTotal_apply]
  exact IsLocalization.map_units _ (⟨_,regular_branch I x zero sep a ha i⟩ :
    nonZeroDivisors (R ⧸ I i))

theorem common_denominator (z : Total I) :
    ∃ t : Base I × nonZeroDivisors (Base I),
      z * algebraMap (Base I) (Total I) t.2 = algebraMap (Base I) (Total I) t.1 := by
  choose q hq using fun i => IsLocalization.surj (nonZeroDivisors (R ⧸ I i)) (z i)
  choose a ha using fun i => Ideal.Quotient.mk_surjective (q i).1
  choose b hb using fun i => Ideal.Quotient.mk_surjective (q i).2.val
  have hu : IsUnit (combine I x b).val := by
    refine Pi.isUnit_iff.mpr fun i => ?_
    rw [combine_apply I x zero,hb]
    exact IsLocalization.map_units _ (⟨_,mul_mem (q i).2.property
      (branchProduct_regular I x sep i)⟩ : nonZeroDivisors (R ⧸ I i))
  have hd : combine I x b ∈ nonZeroDivisors (Base I) :=
    mem_nonZeroDivisors_of_injective (f := (Base I).subtype)
      Subtype.val_injective hu.mem_nonZeroDivisors
  refine ⟨⟨combine I x a,combine I x b,hd⟩,?_⟩
  change z * (combine I x b).val = (combine I x a).val
  funext i
  rw [Pi.mul_apply,combine_apply I x zero,combine_apply I x zero,hb,ha,map_mul,
    ← mul_assoc,hq,map_mul]

theorem total_quotient : IsLocalization (nonZeroDivisors (Base I)) (Total I) := by
  rw [isLocalization_iff]
  refine ⟨regular_maps_to_unit I x zero sep,common_denominator I x zero sep,?_⟩
  intro a b hab
  obtain rfl : a = b := Subtype.ext hab
  exact ⟨1,rfl⟩

end LeanK6.Divisibility.RootAlgebra.Normalization
end
