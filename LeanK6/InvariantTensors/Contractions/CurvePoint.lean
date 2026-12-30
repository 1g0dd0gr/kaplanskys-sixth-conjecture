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

public import LeanK6.InvariantTensors.Contractions.Dimension
public import LeanK6.InvariantTensors.Contractions.NormalizedPoint
public import LeanK6.InvariantTensors.Contractions.DVR

/-! # A point of a horizontal curve with prescribed base embedding (§5.3) -/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors
variable {p : ℕ} [Fact p.Prime]

/-- Localize the chosen curve at the closed point before normalizing it. -/
theorem local_curve_bound {D L : Type*} [CommRing D] [IsDomain D] [Field L]
    [Algebra D L] [IsFractionRing D L]
    [Algebra (PadicInt p) D] [Algebra (PadicInt p) L] [IsScalarTower (PadicInt p) D L]
    [Algebra (Padic p) L] [IsScalarTower (PadicInt p) (Padic p) L]
    (ι : L →ₐ[Padic p] PadicAlgCl p) (m : Ideal D) [m.IsMaximal]
    (π : D) (hπ : π ≠ 0) (hπm : π ∈ m) (x : D) :
    ‖ι (algebraMap D L x)‖ ≤ 1 := by
  let R := Localization.AtPrime m
  let u : R →+* L := IsLocalization.lift (M := m.primeCompl)
    (g := algebraMap D L) fun x => IsLocalization.map_units (M := nonZeroDivisors D)
      L ⟨x.val, m.primeCompl_le_nonZeroDivisors x.property⟩
  let _ := u.toAlgebra
  have hDR : IsScalarTower D R L :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq _ x).symm
  have hRL : IsFractionRing R L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization m.primeCompl R L
  have hR : IsScalarTower (PadicInt p) R L := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply (PadicInt p) D L,
      IsScalarTower.algebraMap_apply (PadicInt p) D R, ← IsScalarTower.algebraMap_apply D R L]
  have hn : algebraMap D R π ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective R m.primeCompl_le_nonZeroDivisors)).mpr hπ
  have hm : algebraMap D R π ∈ IsLocalRing.maximalIdeal R := by
    rwa [← Ideal.mem_under,Localization.AtPrime.under_maximalIdeal]
  rw [IsScalarTower.algebraMap_apply D R L]
  exact curve_point_bound ι _ _ hn hm _

variable {O K D : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K]
    [Algebra (PadicInt p) O] [Algebra (PadicInt p) K] [Algebra (Padic p) K]
    [IsScalarTower (PadicInt p) O K] [IsScalarTower (PadicInt p) (Padic p) K]
    [CommRing D] [IsDomain D] [Algebra O D] [Algebra.FiniteType O D]

/-- Use the dimension formula at the closed point to embed the fraction
field of the curve in the fixed algebraic closure, compatibly with K. -/
theorem curve_embedding (ι : K →ₐ[Padic p] PadicAlgCl p)
    (m : Ideal D) [m.IsMaximal] (hd : m.height = 1) (π : O) (hπ : Irreducible π)
    (hn : algebraMap O D π ≠ 0) (hm : algebraMap O D π ∈ m) :
    ∃ j : FractionRing D →+* PadicAlgCl p,
      (∀ r : O, j (algebraMap D (FractionRing D) (algebraMap O D r)) = ι (algebraMap O K r)) ∧
      ∀ x : D, ‖j (algebraMap D (FractionRing D) x)‖ ≤ 1 := by
  let L := FractionRing D
  have hOL : Function.Injective (algebraMap O L) := by
    rw [IsScalarTower.algebraMap_eq O D L]
    exact (IsFractionRing.injective D L).comp (injective_of_uniformizer _ π hπ hn)
  let e : K →+* L := IsFractionRing.lift hOL
  let _ := e.toAlgebra
  have hOK : IsScalarTower O K L :=
    IsScalarTower.of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap hOL r).symm
  have hfin : Module.Finite K L := curve_fraction_field m hd π hn hm K L
  let _ := ι.toRingHom.toAlgebra
  let j : L →ₐ[K] PadicAlgCl p := IsAlgClosed.lift
  have hj (x : K) : j (algebraMap K L x) = ι x := j.commutes x
  refine ⟨j.toRingHom, ?_, ?_⟩
  · intro r
    change j (algebraMap D L (algebraMap O D r)) = _
    rw [← IsScalarTower.algebraMap_apply O D L,IsScalarTower.algebraMap_apply O K L,hj]
  let _ := ((algebraMap O D).comp (algebraMap (PadicInt p) O)).toAlgebra
  let _ := ((algebraMap K L).comp (algebraMap (Padic p) K)).toAlgebra
  have hT : IsScalarTower (PadicInt p) (Padic p) L := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    change algebraMap D L (algebraMap O D (algebraMap (PadicInt p) O r)) =
      algebraMap K L (algebraMap (Padic p) K (algebraMap (PadicInt p) (Padic p) r))
    rw [← IsScalarTower.algebraMap_apply O D L,IsScalarTower.algebraMap_apply O K L,
      ← IsScalarTower.algebraMap_apply (PadicInt p) O K,
      ← IsScalarTower.algebraMap_apply (PadicInt p) (Padic p) K]
  let j' : L →ₐ[Padic p] PadicAlgCl p :=
    { j.toRingHom with commutes' := fun x => (hj _).trans (ι.commutes x) }
  exact local_curve_bound j' m _ hn hm

end LeanK6.IntegralTensors
