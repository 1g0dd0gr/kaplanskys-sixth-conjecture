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

public import LeanK6.Moduli.RootStacks.BoundaryDivisors.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical

namespace Principal
variable {I : Type} [Fintype I] (p : MvPolynomial I ℂ)
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

variable (s : Set I)

theorem face_radical : (faceIdeal p s).IsRadical :=
  (Ideal.isRadical_iff_quotient_reduced _).mpr (face_reduced p s)

theorem regular_mod_face {i : I} (hi : i ∉ s) :
    projection p s (variableAt p i) ∈ nonZeroDivisors ((space p).Coord ⧸ faceIdeal p s) := by
  let e := quotientEquiv p s
  have he : e (projection p s (variableAt p i)) = variableAt (restrictPoly p s) ⟨i,hi⟩ :=
    restriction_free p s ⟨i,hi⟩
  have ht (z : (space p).Coord ⧸ faceIdeal p s) (h : projection p s (variableAt p i) * z = 0) :
      z = 0 := by
    apply e.injective
    rw [map_zero]
    exact (mem_nonZeroDivisors_iff.mp (regular _ ⟨i,hi⟩)).1 _
      (by rw [← he,← map_mul,h,map_zero])
  exact mem_nonZeroDivisors_iff.mpr ⟨ht,fun z h => ht z ((mul_comm (projection p s (variableAt p i)) z).trans h)⟩

def thick (r : ℕ) : Ideal (space p).Coord :=
  Ideal.span ((fun i => variableAt p i ^ r) '' s)

theorem thick_reduction (r : ℕ) [NeZero r] : (thick p s r).radical = faceIdeal p s := by
  apply le_antisymm
  · apply (face_radical p s).radical_le_iff.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i,h,rfl⟩
    exact (faceIdeal p s).pow_mem_of_mem (Ideal.subset_span (Set.mem_image_of_mem _ h)) r (NeZero.pos r)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,h,rfl⟩
    exact ⟨r,Ideal.subset_span ⟨i,h,rfl⟩⟩

theorem thick_singleton (i : I) (r : ℕ) : thick p {i} r = faceIdeal p {i} ^ r := by
  rw [thick,faceIdeal,Set.image_singleton,Set.image_singleton,Ideal.span_singleton_pow]

end Principal

end LeanK6.Divisibility.RootAlgebra
end
