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

public import LeanK6.InvariantTensors.Contractions.CurvePoint
public import Mathlib.RingTheory.Finiteness.NilpotentKer

/-!
# Lemma 5.3, the dimension-one implication of the dimension formula (p. 21)

A closed point over the uniformizer has finite residue degree. At local dimension one
the special fiber is Artinian at this point. Finiteness of its local ring follows by
lifting finiteness of the residue field across a nilpotent kernel. Zariski's main
theorem gives quasi-finiteness at the point, hence at the generic point, as required
for the field of fractions.
-/

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.OrbitClosure
open LeanK6.IntegralTensors IsLocalRing

variable {O D : Type*} [CommRing O] [CommRing D] [IsDomain D] [Algebra O D]
    [Algebra.FiniteType O D]

omit [IsDomain D] in
/-- Zariski's lemma gives the finite residue degree at a closed point. -/
theorem residue_degree (m : Ideal D) [m.IsMaximal] :
    let _ := Localization.AtPrime.algebraOfLiesOver (m.under O) m
    Module.Finite (m.under O).ResidueField m.ResidueField := by
  let _ := Localization.AtPrime.algebraOfLiesOver (m.under O) m
  have hft : Algebra.FiniteType O m.ResidueField :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType O D)
      (inferInstance : Algebra.FiniteType D m.ResidueField)
  have hf : Algebra.FiniteType (m.under O).ResidueField m.ResidueField :=
    Algebra.FiniteType.of_restrictScalars_finiteType O _ _
  exact finite_of_finite_type_of_isJacobsonRing _ _

section Local
variable {R : Type*} [CommRing R] [Algebra O R] [IsLocalRing R] [IsNoetherianRing R]

/-- The special fiber may have nilpotents. Use the surjection to the
residue field and the Artinian local ring structure to handle them. -/
theorem finite_local_fiber (J : Ideal R)
    (hmin : maximalIdeal R ∈ J.minimalPrimes)
    (hres : Module.Finite O (R ⧸ maximalIdeal R)) :
    Module.Finite O (R ⧸ J) := by
  have hA := quotient_artinian_of_mem_minimalPrimes_of_isLocalRing J hmin
  have hn : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hmin.le
  have hnt := Ideal.Quotient.nontrivial_iff.mpr hn
  have hl := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let f := Ideal.Quotient.factorₐ O hmin.le
  refine Module.finite_of_surjective_of_ker_le_nilradical f
    (Ideal.Quotient.factor_surjective hmin.le) ?_ (IsNoetherian.noetherian _)
  rw [Ring.KrullDimLE.nilradical_eq_maximalIdeal]
  exact le_maximalIdeal (RingHom.ker_ne_top f.toRingHom)
end Local

variable [IsDomain O] [IsDiscreteValuationRing O]

/-- At a height-one point where the uniformizer is nonzero but not a unit,
the maximal ideal of the local ring is minimal over the special fiber ideal. -/
theorem fiber_minimal (m : Ideal D) [m.IsMaximal] (hd : m.height = 1)
    (π : O) (hn : algebraMap O D π ≠ 0) (hm : algebraMap O D π ∈ m) :
    maximalIdeal (Localization.AtPrime m) ∈
      ((m.under O).map (algebraMap O (Localization.AtPrime m))).minimalPrimes := by
  let R := Localization.AtPrime m
  let J := (m.under O).map (algebraMap O R)
  have hD := Algebra.FiniteType.isNoetherianRing O D
  have hle : J ≤ maximalIdeal R := by
    unfold J
    rw [IsScalarTower.algebraMap_eq O D R,← Ideal.map_map,
      ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono Ideal.map_comap_le
  have hπ : algebraMap O R π ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply O D R]
    exact (map_ne_zero_iff _ (IsLocalization.injective R m.primeCompl_le_nonZeroDivisors)).mpr hn
  have hJ : Ideal.span {algebraMap O R π} ≤ J :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ hm))
  have hR : (maximalIdeal R).height = 1 := by
    rw [← WithBot.coe_inj, maximalIdeal_height_eq_ringKrullDim,
      IsLocalization.AtPrime.ringKrullDim_eq_height m R,hd]
  apply Ideal.mem_minimalPrimes_of_height_le hle
  rw [hR]
  exact (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hπ)).trans (Ideal.height_mono hJ)

/-- Height one and finite residue degree imply quasi-finiteness at the point. -/
theorem quasiFinite_of_height_one (m : Ideal D) [m.IsMaximal] (hd : m.height = 1)
    (π : O) (hπ : π ≠ 0) (hn : algebraMap O D π ≠ 0) (hm : algebraMap O D π ∈ m)
    (hres : let _ := Localization.AtPrime.algebraOfLiesOver (m.under O) m
      Module.Finite (m.under O).ResidueField m.ResidueField) :
    Algebra.QuasiFiniteAt O m := by
  have hD := Algebra.FiniteType.isNoetherianRing O D
  have hp : (m.under O).IsMaximal := Ideal.IsPrime.isMaximal inferInstance (by
    intro h
    have hmem : π ∈ m.under O := hm
    rw [h,Ideal.mem_bot] at hmem
    exact hπ hmem)
  let _ := Localization.AtPrime.algebraOfLiesOver (m.under O) m
  have hfm : Module.Finite (m.under O).ResidueField m.ResidueField := hres
  have hr : Module.Finite O m.ResidueField := .trans (m.under O).ResidueField _
  have hmin := fiber_minimal m hd π hn hm
  have hfin := finite_local_fiber (O := O) _ hmin hr
  have hw : Algebra.WeaklyQuasiFiniteAt O m := by
    rw [Algebra.weaklyQuasiFiniteAt_iff]
    infer_instance
  exact Algebra.QuasiFiniteAt.of_weaklyQuasiFiniteAt m

/-- The special case of the dimension formula used in Lemma 5.3. -/
theorem curve_fraction_field (m : Ideal D) [m.IsMaximal] (hd : m.height = 1)
    (π : O) (hπ : π ≠ 0) (hn : algebraMap O D π ≠ 0) (hm : algebraMap O D π ∈ m)
    (K L : Type*) [Field K] [Field L] [Algebra O K] [Algebra O L] [Algebra D L]
    [Algebra K L] [IsScalarTower O D L] [IsScalarTower O K L] [IsFractionRing D L] :
    Module.Finite K L := by
  have hq := quasiFinite_of_height_one m hd π hπ hn hm (residue_degree m)
  have h₀ : Algebra.QuasiFiniteAt O (⊥ : Ideal D) :=
    Algebra.QuasiFiniteAt.of_le (bot_le : (⊥ : Ideal D) ≤ m)
  have hL : IsLocalization (⊥ : Ideal D).primeCompl L := by
    rw [Ideal.primeCompl_bot]
    exact ‹IsFractionRing D L›
  let e := IsLocalization.algEquiv (⊥ : Ideal D).primeCompl
    (Localization.AtPrime (⊥ : Ideal D)) L
  have hO : Algebra.QuasiFinite O L :=
    (Algebra.QuasiFinite.iff_of_algEquiv (e.restrictScalars O)).mp h₀
  have hK := Algebra.QuasiFinite.of_restrictScalars O K L
  exact Module.Finite.of_quasiFinite

end LeanK6.Divisibility.OrbitClosure
