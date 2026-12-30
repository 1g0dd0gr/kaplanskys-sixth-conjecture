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

public import LeanK6.InvariantTensors.IntegralOrbits.Dimension
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.FieldTheory.FinTrdeg

@[expose] public section
open LeanK6.Divisibility.OrbitClosure IsLocalRing
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
namespace LeanK6.Divisibility.OrbitClosure

variable {O D : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing D] [IsDomain D] [Algebra O D] [Algebra.FiniteType O D]

theorem parameters (m : Ideal D) [m.IsMaximal] (hp : (m.under O).IsMaximal)
    (hOD : Function.Injective (algebraMap O D)) :
    let I := (m.under O).map (algebraMap O D)
    ∃ (s : Finset (D ⧸ I)) (x : s → D),
      m.height = 1 + (s.card : ℕ∞) ∧ (∀ j, x j ∈ m) ∧
        ∀ j : Ideal D, j.IsPrime → j ≤ m → I ≤ j → (∀ k, x k ∈ j) → m ≤ j := by
  let I := (m.under O).map (algebraMap O D)
  let f := Ideal.Quotient.mk I
  have hD := Algebra.FiniteType.isNoetherianRing O D
  have ht := Module.isTorsionFree_iff_algebraMap_injective.mpr hOD
  have he := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (m.under O) m
  have hI : I ≤ m := Ideal.map_comap_le
  have hm : (m.map f).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hI)
  obtain ⟨s,hs,hcard⟩ := (m.map f).exists_finset_card_eq_height_of_isNoetherianRing
  have lift (k : s) : ∃ z : D, f z = k.val := Ideal.Quotient.mk_surjective _
  choose x hx using lift
  refine ⟨s,x,?_,?_,?_⟩
  · rw [hcard,he,IsPrincipalIdealRing.height_eq_one_of_isMaximal (m.under O)
      (IsDiscreteValuationRing.not_isField O)]
  · intro k
    apply (Ideal.mem_quotient_iff_mem hI).mp
    change f (x k) ∈ m.map f
    rw [hx]
    exact hs.le (Ideal.subset_span k.property)
  · intro j hj hjm hIj hjx
    have hj' : (j.map f).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hIj)
    have hspan : Ideal.span (s : Set (D ⧸ I)) ≤ j.map f := by
      refine Ideal.span_le.mpr ?_
      intro y hy
      let k : s := ⟨y,hy⟩
      change k.val ∈ j.map f
      rw [← hx]
      exact Ideal.mem_map_of_mem _ (hjx k)
    have e := hs.2 ⟨hj',hspan⟩ (Ideal.map_mono hjm)
    intro r hr
    exact (Ideal.mem_quotient_iff_mem hIj).mp (e (Ideal.mem_map_of_mem _ hr))

omit [IsDomain D] in
theorem local_quasi_finite {S : Type*} [CommRing S] [IsNoetherianRing S]
    [Algebra O S] [Algebra S D] [IsScalarTower O S D]
    (m : Ideal D) [m.IsMaximal] (hp : (m.under O).IsMaximal)
    (hmin : m ∈ ((m.under S).map (algebraMap S D)).minimalPrimes) :
    Algebra.QuasiFiniteAt S m := by
  have hD := Algebra.FiniteType.isNoetherianRing O D
  have hft : Algebra.FiniteType S D := .of_restrictScalars_finiteType O _ _
  let _ := Localization.AtPrime.algebraOfLiesOver (m.under O) m
  have hr : Module.Finite (m.under O).ResidueField m.ResidueField := residue_degree m
  have hO : Module.Finite O m.ResidueField := .trans (m.under O).ResidueField _
  have hS : Module.Finite S m.ResidueField := .of_restrictScalars_finite O S _
  let B := Localization.AtPrime m
  have hj : maximalIdeal B ∈ ((m.under S).map (algebraMap S B)).minimalPrimes := by
    rw [IsScalarTower.algebraMap_eq S D B, ← Ideal.map_map,
      IsLocalization.minimalPrimes_map m.primeCompl B, Set.mem_preimage,
      Localization.AtPrime.under_maximalIdeal]
    exact hmin
  have hfin := finite_local_fiber (O := S) _ hj hS
  have hw : Algebra.WeaklyQuasiFiniteAt S m := by
    rw [Algebra.weaklyQuasiFiniteAt_iff]
    infer_instance
  exact Algebra.QuasiFiniteAt.of_weaklyQuasiFiniteAt m

end LeanK6.Divisibility.OrbitClosure
