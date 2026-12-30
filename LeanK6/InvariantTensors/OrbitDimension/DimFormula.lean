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

public import LeanK6.InvariantTensors.OrbitDimension.DimChain
public import LeanK6.InvariantTensors.OrbitDimension.DimParameters
public import LeanK6.InvariantTensors.OrbitDimension.DimGeneric

@[expose] public section
open LeanK6.IntegralTensors
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace LeanK6.Divisibility.OrbitClosure
variable {O D : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing D] [IsDomain D] [Algebra O D] [Algebra.FiniteType O D]

theorem closed_dimension (m : Ideal D) [m.IsMaximal] (hp : (m.under O).IsMaximal)
    (hOD : Function.Injective (algebraMap O D))
    (K L : Type*) [Field K] [Field L] [Algebra O K] [Algebra O L] [Algebra D L]
    [Algebra K L] [IsScalarTower O D L] [IsScalarTower O K L] [IsFractionRing D L]
    [IsFractionRing O K] :
    ∃ n : ℕ, m.height = 1 + (n : ℕ∞) ∧ Algebra.trdeg K L = n := by
  classical
  obtain ⟨s,x,hd,hx,hmin⟩ := parameters m hp hOD
  let S := MvPolynomial s O
  let f : S →ₐ[O] D := MvPolynomial.aeval x
  let _ := f.toAlgebra
  have hOD' : IsScalarTower O S D := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let _ := ((algebraMap D L).comp (algebraMap S D)).toAlgebra
  have hSL : IsScalarTower S D L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hOL : IsScalarTower O S L := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    rw [IsScalarTower.algebraMap_apply S D L,← IsScalarTower.algebraMap_apply O S D,
      ← IsScalarTower.algebraMap_apply O D L]
  have hmin' : m ∈ ((m.under S).map (algebraMap S D)).minimalPrimes := by
    refine ⟨⟨inferInstance,Ideal.map_comap_le⟩,?_⟩
    rintro j ⟨hj,hj'⟩ hjm
    apply hmin j hj hjm
    · rw [IsScalarTower.algebraMap_eq O S D, ← Ideal.map_map]
      refine le_trans (Ideal.map_mono ?_) hj'
      rw [Ideal.map_le_iff_le_comap]
      exact le_of_eq (Ideal.under_under (A := O) (B := S) m).symm
    · intro k
      have hy : algebraMap S D (MvPolynomial.X k) = x k := MvPolynomial.aeval_X x k
      rw [← hy]
      apply hj'
      refine Ideal.mem_map_of_mem _ ?_
      change algebraMap S D (MvPolynomial.X k) ∈ m
      rw [hy]
      exact hx k
  have hq := local_quasi_finite m hp hmin'
  have hD := Algebra.FiniteType.isNoetherianRing O D
  have dim : ringKrullDim S ≤ m.height := by
    unfold S
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      IsPrincipalIdealRing.ringKrullDim_eq_one O (IsDiscreteValuationRing.not_isField O),
      hd, Nat.card_eq_fintype_card,Fintype.card_coe]
    norm_cast
  have hSLi : Function.Injective (algebraMap S L) :=
    (IsFractionRing.injective D L).comp (faithful_of_maximal_height m dim)
  have halg : Algebra.IsAlgebraic S L := generically_algebraic m hSLi
  refine ⟨s.card,hd,?_⟩
  rw [trdeg_base O K L]
  simpa [Nat.card_eq_fintype_card] using trdeg_polynomial (ι := s) (O := O) hSLi

theorem curve_via_dimension (m : Ideal D) [m.IsMaximal] (hd : m.height = 1)
    (π : O) (hπ : Irreducible π) (hn : algebraMap O D π ≠ 0) (hm : algebraMap O D π ∈ m)
    (K L : Type*) [Field K] [Field L] [Algebra O K] [Algebra O L] [Algebra D L]
    [Algebra K L] [IsScalarTower O D L] [IsScalarTower O K L] [IsFractionRing D L]
    [IsFractionRing O K] : Module.Finite K L := by
  have hp : (m.under O).IsMaximal := Ideal.IsPrime.isMaximal inferInstance (by
    intro h
    have hmem : π ∈ m.under O := hm
    rw [h,Ideal.mem_bot] at hmem
    exact hπ.ne_zero hmem)
  obtain ⟨n,h,htr⟩ := closed_dimension m hp (injective_of_uniformizer _ π hπ hn) K L
  rw [hd] at h
  norm_cast at h
  obtain rfl : n = 0 := by omega
  have halg := trdeg_eq_zero_iff.mp (by simpa using htr : Algebra.trdeg K L = 0)
  have hD : Algebra.EssFiniteType D L := .of_isLocalization L (nonZeroDivisors D)
  have ho : Algebra.EssFiniteType O L :=
    Algebra.EssFiniteType.comp O D L
  have hk : Algebra.EssFiniteType K L := .of_comp O K L
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

end LeanK6.Divisibility.OrbitClosure
