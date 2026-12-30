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

public import LeanK6.InvariantTensors.Contractions.PadicIntegral
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# The normalized local point (§5.3)

After the field degree calculation, normalize the one dimensional
local ring inside its fraction field and choose a maximal ideal above
the chosen point. We check directly that the localization maps into
the valuation ring for our fixed p-adic embedding.
-/

@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]
    [Algebra (PadicInt p) L] [Algebra (Padic p) L]
    [IsScalarTower (PadicInt p) (Padic p) L]

/-- On a normal local model with a point above π = 0, a coordinate of
norm greater than one would force π to become a unit. -/
theorem integral_at_normal_point {B : Type*} [CommRing B] [IsDomain B]
    [Algebra (PadicInt p) B] [Algebra B L] [IsScalarTower (PadicInt p) B L]
    [IsFractionRing B L] [IsIntegrallyClosed B]
    (ι : L →ₐ[Padic p] PadicAlgCl p) (n : Ideal B) [n.IsPrime]
    (π : B) (hπ : π ≠ 0) (hπn : π ∈ n) (x : B) :
    ‖ι (algebraMap B L x)‖ ≤ 1 := by
  by_contra! h
  let u := algebraMap B L x
  let w := algebraMap B L π
  have hw : w ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hπ
  have hu : u ≠ 0 := by
    intro he
    change 1 < ‖ι u‖ at h
    simp [he] at h
    exact (not_lt_of_ge zero_le_one) h
  have hw' : 0 < ‖ι w‖ := norm_pos_iff.mpr ((map_ne_zero_iff ι ι.injective).mpr hw)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hw' (inv_lt_one_of_one_lt₀ h)
  have hsmall : ‖ι (u⁻¹ ^ k / w)‖ ≤ 1 := by
    rw [map_div₀, map_pow, map_inv₀, norm_div, norm_pow, norm_inv,
      div_le_iff₀ hw', one_mul]
    exact hk.le
  have hi : IsIntegral B (u⁻¹ ^ k / w) :=
    (integral_of_embedding_norm_le_one ι _ hsmall).tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have he : π * (y * x ^ k) = 1 := by
    apply IsFractionRing.injective B L
    rw [map_mul, map_mul, map_pow, hy, map_one]
    change w * (u⁻¹ ^ k / w * u ^ k) = 1
    rw [inv_pow]
    field_simp
  have hm : (1 : B) ∈ n := he ▸ n.mul_mem_right (y * x ^ k) hπn
  exact (show n.IsPrime from inferInstance).ne_top (n.eq_top_iff_one.mpr hm)

section
variable {R : Type*} [CommRing R] [IsDomain R]
    [Algebra (PadicInt p) R] [Algebra R L] [IsScalarTower (PadicInt p) R L]

/-- Localizing a normal domain at a prime over the special point gives
a ring of integral coordinates in the fixed extension. -/
theorem normal_localization [IsIntegrallyClosed R] [IsFractionRing R L]
    (ι : L →ₐ[Padic p] PadicAlgCl p) (n : Ideal R) [n.IsPrime]
    (π : R) (hπ : π ≠ 0) (hπn : π ∈ n) :
    ∃ φ : Localization.AtPrime n →+* L,
      (∀ x : R, φ (algebraMap R _ x) = algebraMap R L x) ∧
      ∀ z, ‖ι (φ z)‖ ≤ 1 := by
  let B := Localization.AtPrime n
  have hM : n.primeCompl ≤ nonZeroDivisors R := by
    intro x hx
    exact mem_nonZeroDivisors_of_ne_zero fun e => hx (e.symm ▸ n.zero_mem)
  have hB : IsIntegrallyClosed B := isIntegrallyClosed_of_isLocalization B n.primeCompl hM
  let φ : B →+* L := IsLocalization.lift (M := n.primeCompl)
    (g := algebraMap R L) (fun x => IsLocalization.map_units (M := nonZeroDivisors R) L ⟨x.val, hM x.property⟩)
  have hφ (x : R) : φ (algebraMap R B x) = algebraMap R L x :=
    IsLocalization.lift_eq _ _
  refine ⟨φ, hφ, ?_⟩
  letI := φ.toAlgebra
  have hT : IsScalarTower R B L := IsScalarTower.of_algebraMap_eq fun x => (hφ x).symm
  have hF : IsFractionRing B L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization n.primeCompl B L
  have hZ : IsScalarTower (PadicInt p) B L := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply (PadicInt p) R L,
      IsScalarTower.algebraMap_apply (PadicInt p) R B, ← IsScalarTower.algebraMap_apply R B L]
  have hπB : algebraMap R B π ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective B hM)).mpr hπ
  have hπM : algebraMap R B π ∈ IsLocalRing.maximalIdeal B := by
    rwa [← Ideal.mem_under, Localization.AtPrime.under_maximalIdeal]
  exact integral_at_normal_point ι _ _ hπB hπM

end
end LeanK6.IntegralTensors

