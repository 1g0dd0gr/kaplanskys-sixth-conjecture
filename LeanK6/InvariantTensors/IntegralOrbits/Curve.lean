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

public import LeanK6.InvariantTensors.OrbitDimension.DimFormula
public import LeanK6.InvariantTensors.IntegralOrbits.Orbit
public import LeanK6.InvariantTensors.Contractions.FiberPoint
public import LeanK6.InvariantTensors.Contractions.Generic

/-!
# Lemma 5.3, the curve through a closed point of the special fiber (p. 21)

The choice of the closed point is separated from the argument that applies
to *any* such point. The height bounds enter through `curve_in_image`
and the dimension formula through `OrbitClosure.curve_via_dimension`.
Normalization and localization supply the integral
point before the generic point is lifted to the split group.
-/

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.OrbitClosure
open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit
open LeanK6.IntegralTensors.Orbit.Split

section Curve
variable {p : ℕ} [Fact p.Prime]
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
  have hfin : Module.Finite K L := curve_via_dimension m hd π hπ hn hm K L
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

end Curve

section IntegralPoint
variable {p : ℕ} [Fact p.Prime] {O K A B : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K]
    [Algebra (PadicInt p) O] [Algebra (PadicInt p) K] [Algebra (Padic p) K]
    [IsScalarTower (PadicInt p) O K] [IsScalarTower (PadicInt p) (Padic p) K]
    [CommRing A] [IsDomain A] [Algebra O A] [Algebra.FiniteType O A]
    [CommRing B] [IsDomain B]

/-- From a closed point `m` of the special fiber, take the curve cut out
by all parameters but the first. Its generic point is in the prescribed
image, and its fraction field admits the required integral realization. -/
theorem integral_point_at (ι : K →ₐ[Padic p] PadicAlgCl p)
    (hinj : Function.Injective (algebraMap O A))
    (f : A →+* B) (hf : Function.Injective f) (hft : f.FiniteType)
    (π : O) (hπ : Irreducible π) (m : Ideal A) [m.IsMaximal]
    (hπm : algebraMap O A π ∈ m) :
    ∃ ψ : B →+* PadicAlgCl p, (∀ r, ψ (f (algebraMap O A r)) = ι (algebraMap O K r)) ∧
      ∀ x, ‖ψ (f x)‖ ≤ 1 := by
  have hA := Algebra.FiniteType.isNoetherianRing O A
  have hn : algebraMap O A π ≠ 0 := (map_ne_zero_iff _ hinj).mpr hπ.ne_zero
  obtain ⟨q,Q,hq,hQ,hv,hqm,hqπ,hd⟩ := curve_in_image f hf hft m _ hn hπm
  let D := A ⧸ q
  let r := Ideal.Quotient.mk q
  let n := m.map r
  have hn : n.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le
    Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hqm)
  have hqd : algebraMap O D π ≠ 0 :=
    fun h => hqπ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hmn : algebraMap O D π ∈ n := Ideal.mem_map_of_mem r hπm
  obtain ⟨j,hj,hb⟩ := curve_embedding ι n hd π hπ hqd hmn
  obtain ⟨ψ,hψ⟩ := point_above_prime f hft q Q hv (algebraMap D (FractionRing D))
    (IsFractionRing.injective D _) j
  refine ⟨ψ,fun x => (hψ _).trans (hj x),fun x => ?_⟩
  rw [hψ]
  exact hb _

end IntegralPoint

variable {I J : Type*} [Fintype I] [Fintype J] (d : I → ℕ) (s t : J → List I)
    {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (Padic p) K]
    [Algebra (PadicInt p) K] [IsScalarTower (PadicInt p) (Padic p) K]
    [FiniteDimensional (Padic p) K] (ι : K →ₐ[Padic p] PadicAlgCl p)
    (a : Coefficient d s t → K)

/-- Nonempty special fiber, expressed by a maximal ideal over a uniformizer. -/
theorem closed_point (h : Diagrams d s t p (ι ∘ a))
    (π : baseRing ι) (hπ : Irreducible π) :
    ∃ m : Ideal (model d s t (baseRing ι) a), m.IsMaximal ∧
      algebraMap (baseRing ι) (model d s t (baseRing ι) a) π ∈ m := by
  have hu := uniformizer_nonunit d s t ι a h π hπ
  obtain ⟨m,hm,hsub⟩ := Ideal.exists_le_maximal
    (Ideal.span {algebraMap (baseRing ι) (model d s t (baseRing ι) a) π})
    (mt Ideal.span_singleton_eq_top.mp hu)
  exact ⟨m,hm,hsub (Ideal.subset_span (Set.mem_singleton _))⟩

/-- Specialize the universal matrices at the point above the curve. Their two
sets of entries give the change of basis and its inverse. -/
theorem gauge_at_point (π : baseRing ι) (hπ : Irreducible π)
    (m : Ideal (model d s t (baseRing ι) a)) [m.IsMaximal]
    (hm : algebraMap (baseRing ι) (model d s t (baseRing ι) a) π ∈ m) :
    ∃ g : GaugeIndex d → PadicAlgCl p, IsGauge d g ∧
      ∀ i, transformed d s t (ι ∘ a) g i ∈ integers p := by
  let O := baseRing ι
  let A := model d s t O a
  let B := Coord d K
  let _ := (baseMap ι).toAlgebra
  have hO : IsScalarTower (PadicInt p) O K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hD : IsDiscreteValuationRing O := base_dvr ι
  have hA : IsDomain A := model_domain d s t O a
  have hB : IsDomain B := domain d K
  have ht : Algebra.FiniteType O A := model_finite d s t O a
  have hf : (algebraMap A B).FiniteType :=
    RingHom.finiteType_algebraMap.mpr (orbit_finite d s t O a)
  have hAB : Function.Injective (algebraMap A B) := fun _ _ h => Subtype.ext h
  obtain ⟨φ,hφ,hb⟩ := integral_point_at ι (model_injective d s t O a)
    (algebraMap A B) hAB hf π hπ m hm
  have he : φ.comp (inc d K) = ι.toRingHom :=
    IsFractionRing.ringHom_ext (A := O) hφ
  refine ⟨φ ∘ entries d K,specializing d φ,?_⟩
  have ha : φ ∘ tuple d s t a = transformed d s t (ι ∘ a) (φ ∘ entries d K) := by
    rw [map_tuple,he]
    rfl
  intro i
  rw [← ha,mem_integers_iff]
  exact hb (variableImage d s t O a i)

end LeanK6.Divisibility.OrbitClosure
