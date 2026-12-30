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
public import LeanK6.InvariantTensors.Contractions.Normalization
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors
variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]
    [Algebra (PadicInt p) L] [Algebra (Padic p) L]
    [IsScalarTower (PadicInt p) (Padic p) L]
    {R : Type*} [CommRing R] [IsDomain R]
    [Algebra (PadicInt p) R] [Algebra R L] [IsScalarTower (PadicInt p) R L]

/-- The ring R in this application is the one-dimensional local domain
of the curve at the chosen point. We normalize in its own fraction field,
take a maximal ideal above m, and pass to the corresponding local ring. -/
theorem normalization_point [IsFractionRing R L] (ι : L →ₐ[Padic p] PadicAlgCl p)
    (m : Ideal R) [m.IsMaximal] (π : R) (hπ : π ≠ 0) (hπm : π ∈ m) :
    ∃ (n : Ideal (integralClosure R L)) (_ : n.IsMaximal), n.LiesOver m ∧
      ∃ φ : Localization.AtPrime n →+* L,
        (∀ x : R, φ (algebraMap (integralClosure R L) _
          (algebraMap R (integralClosure R L) x)) = algebraMap R L x) ∧
        ∀ z, ‖ι (φ z)‖ ≤ 1 := by
  let C := integralClosure R L
  have hC : IsIntegrallyClosed C := integralClosure.isIntegrallyClosedOfFiniteExtension L
  have hf : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension L L
  have hinj : Function.Injective (algebraMap R C) :=
    Function.Injective.of_comp (f := algebraMap C L) (by
      rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
      exact IsFractionRing.injective R L)
  obtain ⟨n, hn, hmn⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := C) m
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  have hnπ : algebraMap R C π ∈ n := (Ideal.mem_under R n).mp (hmn.symm ▸ hπm)
  obtain ⟨φ, hφ, hb⟩ := normal_localization ι n (algebraMap R C π)
    ((map_ne_zero_iff _ hinj).mpr hπ) hnπ
  refine ⟨n, hn, (Ideal.liesOver_iff _ _).mpr hmn.symm, φ, ?_, hb⟩
  intro x
  exact (hφ _).trans (IsScalarTower.algebraMap_apply R C L x).symm

theorem curve_point_bound [IsFractionRing R L] (ι : L →ₐ[Padic p] PadicAlgCl p)
    (m : Ideal R) [m.IsMaximal] (π : R) (hπ : π ≠ 0) (hπm : π ∈ m)
    (x : R) : ‖ι (algebraMap R L x)‖ ≤ 1 := by
  obtain ⟨n, hn, _, φ, hφ, hb⟩ := normalization_point ι m π hπ hπm
  rw [← hφ]
  exact hb _

end LeanK6.IntegralTensors
