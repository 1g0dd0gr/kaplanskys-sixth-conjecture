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

public import LeanK6.InvariantTensors.TensorOrbits.Model
public import LeanK6.InvariantTensors.Contractions.OrbitPoint
public import LeanK6.InvariantTensors.Contractions.BaseField

/-! # Pulling back the coordinate lattices along an integral orbit point -/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors.Orbit.Split

variable {I J : Type*} [Fintype I] [Finite J] (d : I → ℕ) (s t : J → List I)
    {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (Padic p) K]
    [Algebra (PadicInt p) K] [IsScalarTower (PadicInt p) (Padic p) K]
    [FiniteDimensional (Padic p) K] (ι : K →ₐ[Padic p] PadicAlgCl p)
    (a : Coefficient d s t → K)

theorem obtain_gauge (π : baseRing ι) (hπ : Irreducible π)
    (hu : ¬ IsUnit (algebraMap (baseRing ι) (model d s t (baseRing ι) a) π)) :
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
  obtain ⟨φ,hφ,hb⟩ := orbit_point ι (model_injective d s t O a)
    (algebraMap A B) hAB hf π hπ hu
  have he : φ.comp (inc d K) = ι.toRingHom :=
    IsFractionRing.ringHom_ext (A := O) hφ
  refine ⟨φ ∘ entries d K,specializing d φ,?_⟩
  have ha : φ ∘ tuple d s t a = transformed d s t (ι ∘ a) (φ ∘ entries d K) := by
    rw [map_tuple,he]
    rfl
  intro i
  rw [← ha,mem_integers_iff]
  exact hb (variableImage d s t O a i)

end LeanK6.IntegralTensors.Orbit.Split
