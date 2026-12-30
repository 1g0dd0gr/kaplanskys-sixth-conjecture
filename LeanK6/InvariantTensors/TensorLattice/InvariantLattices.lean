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

public import LeanK6.InvariantTensors.TensorLattice.Transport
public import LeanK6.InvariantTensors.TensorLattice.Valuation
public import LeanK6.InvariantTensors.IntegralOrbits.Curve

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.TensorLattice
open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit
open LeanK6.GroundField Module
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {I J k : Type*} [Field k] {V : I → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] {d : I → ℕ}

variable [Fintype I] [Fintype J] [∀ i, FiniteDimensional k (V i)]
    {p : ℕ} [Fact p.Prime] [Algebra (Padic p) k] [FiniteDimensional (Padic p) k]
    (O : ValuationSubring k) (hO : Over p O)
    (s t : J → List I) (x : ∀ j, Mixed k V (s j) (t j))

abbrev ranks (k : Type*) [Field k] {I : Type*} (V : I → Type*) [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] : I → ℕ := fun i => finrank k (V i)

include hO in
theorem finite_lattices (h : Integral O s t x) (ι : k →ₐ[Padic p] PadicAlgCl p) :
    let _ := ι.toRingHom.toAlgebra
    ∃ E : IntermediateField k (PadicAlgCl p), FiniteDimensional k E ∧
      let R := (integers p).comap E.val.toRingHom
      R.comap (algebraMap k E) = O ∧
      ∃ B : SetOfBases E (ranks k V) (extended k E V), (∀ i, IsFull R (B i)) ∧
        ∀ j, extendTuple E s t x j ∈ mixedLattice R (family R B) (s j) (t j) := by
  let d := ranks k V
  let b : SetOfBases k d V := fun i => Module.finBasis k (V i)
  let a := coordinates b s t x
  have eq := valuation_eq ι hO
  have hc : Diagrams d s t p (ι ∘ a) := (integral_iff_diagrams ι b s t x).mp (eq.symm ▸ h)
  let _ := ((algebraMap (Padic p) k).comp (algebraMap (PadicInt p) (Padic p))).toAlgebra
  have hT : IsScalarTower (PadicInt p) (Padic p) k := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hD := base_dvr ι
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (baseRing ι)
  obtain ⟨m,hm,hπm⟩ := OrbitClosure.closed_point d s t ι a hc π hπ
  obtain ⟨g,hg,hi⟩ := OrbitClosure.gauge_at_point d s t ι a π hπ m hπm
  let _ := ι.toRingHom.toAlgebra
  have ht : IsScalarTower (Padic p) k (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq fun r => (ι.commutes r).symm
  have ha : Algebra.IsAlgebraic k (PadicAlgCl p) :=
    Algebra.IsAlgebraic.tower_top (K := Padic p) k
  obtain ⟨E,hE,B⟩ := finite_extension_of_gauge d s t a g hg hi
  exact ⟨E,hE,(extends_ground ι E).trans eq,(full_iff_coordinates _ b s t x).mpr B⟩

include hO in
theorem lemma_5_3 (h : Integral O s t x) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E), FiniteDimensional k E ∧
      ∃ R : ValuationSubring E, R.comap (algebraMap k E) = O ∧
      ∃ B : SetOfBases E (ranks k V) (extended k E V), (∀ i, IsFull R (B i)) ∧
        ∀ j, extendTuple E s t x j ∈ mixedLattice R (family R B) (s j) (t j) := by
  let ι : k →ₐ[Padic p] PadicAlgCl p := IsAlgClosed.lift
  let _ := ι.toRingHom.toAlgebra
  obtain ⟨E,hE,he,B⟩ := finite_lattices O hO s t x h ι
  exact ⟨E,inferInstance,inferInstance,hE,_,he,B⟩

end LeanK6.Divisibility.TensorLattice
end
