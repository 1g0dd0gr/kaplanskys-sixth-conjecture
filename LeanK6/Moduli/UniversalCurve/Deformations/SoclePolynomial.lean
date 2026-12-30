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

public import LeanK6.Moduli.UniversalCurve.Deformations.SocleFractions

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered


namespace Models.Socle

open Polynomial
open scoped nonZeroDivisors

variable {R A L : Type} [CommRing R] [CommRing A] [CommRing L]

theorem unit_coeff [IsLocalRing L] (φ : R[X] →+* L)
    (locality : ∀ r : R, IsUnit (φ (Polynomial.C r)) → IsUnit r) {s : R[X]} (hs : IsUnit (φ s)) :
    ∃ n, IsUnit (s.coeff n) := by
  by_contra! h
  have v : φ s ∈ IsLocalRing.maximalIdeal L := by
    rw [s.as_sum_range_C_mul_X_pow,map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [map_mul]
    apply Ideal.mul_mem_right
    exact fun z => h i (locality _ z)
  exact v hs

theorem remove_factor {a s : R[X]} {r : R} (hs : ∃ n, IsUnit (s.coeff n))
    (h : Polynomial.C r ∣ s * a) : Polynomial.C r ∣ a := by
  let I := Ideal.span ({r} : Set R)
  let q := Ideal.Quotient.mk I
  have test (p : R[X]) : Polynomial.C r ∣ p ↔ p.map q = 0 := by
    rw [C_dvd_iff_dvd_coeff]
    constructor
    · intro d
      ext i
      rw [coeff_map,coeff_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (d i))
    intro d i
    apply Ideal.mem_span_singleton.mp
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      ((coeff_map q i).symm.trans (d ▸ coeff_zero i))
  obtain ⟨n,e⟩ := hs
  have reg : s.map q ∈ (R ⧸ I)[X]⁰ :=
    mem_nonZeroDivisors_of_coeff_mem n (by
      rw [coeff_map]
      exact (e.map q).mem_nonZeroDivisors)
  rw [test,Polynomial.map_mul] at h
  exact (test _).mpr (mem_nonZeroDivisors_iff_left.mp reg _ h)

theorem free_coord [Algebra R[X] A] [Module.Free R[X] A]
    {u : A} (hu : u ≠ 0) : ∃ f : A →ₗ[R[X]] R[X], f u ≠ 0 := by
  let b := Module.Free.chooseBasis R[X] A
  by_contra! h
  apply hu
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  rw [map_zero]
  exact h (b.coord i)

theorem free_over_line [Algebra R[X] A] [Module.Free R[X] A] [IsLocalRing L]
    {φ : A →+* L} (h : Fractions φ)
    (norm : ∀ s : A, IsUnit (φ s) → ∃ p : R[X],
      IsUnit (φ (algebraMap R[X] A p)) ∧ s ∣ algebraMap R[X] A p)
    (locality : ∀ r : R, IsUnit (φ (algebraMap R[X] A (Polynomial.C r))) → IsUnit r)
    (w : Supported (φ.comp ((algebraMap R[X] A).comp Polynomial.C))) : Common R := by
  obtain ⟨u,hu,v⟩ := h.numerator _ w
  obtain ⟨f,hf⟩ := free_coord (R:=R) hu
  have exists_coeff : ∃ n, (f u).coeff n ≠ 0 := by
    by_contra! e
    apply hf
    ext i
    rw [e,coeff_zero]
  obtain ⟨n,hn⟩ := exists_coeff
  refine ⟨_,hn,fun r hr => ?_⟩
  obtain ⟨s,hs,a⟩ := v r hr
  obtain ⟨p,hp,k⟩ := norm s hs
  have div : algebraMap R[X] A (Polynomial.C r) ∣ algebraMap R[X] A p * u :=
    a.trans (mul_dvd_mul_right k _)
  obtain ⟨b,e⟩ := div
  apply (C_dvd_iff_dvd_coeff r (f u)).mp _ n
  apply remove_factor (unit_coeff (φ.comp (algebraMap R[X] A)) locality hp)
  refine ⟨f b,?_⟩
  rw [← smul_eq_mul,← map_smul,Algebra.smul_def,e,← Algebra.smul_def,map_smul,smul_eq_mul]

theorem line [IsLocalRing L] {φ : R[X] →+* L} (h : Fractions φ)
    (locality : ∀ r : R, IsUnit (φ (Polynomial.C r)) → IsUnit r) (w : Supported (φ.comp Polynomial.C)) :
    Common R :=
  free_over_line h (fun s hs => ⟨s,hs,dvd_refl _⟩) locality w

end Models.Socle

end LeanK6.Divisibility.RootAlgebra.Ratios
end
