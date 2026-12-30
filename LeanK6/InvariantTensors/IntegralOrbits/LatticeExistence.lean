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

public import LeanK6.InvariantTensors.TensorLattice.InvariantLattices

/-!
# Lemma 5.3 and the following paragraph (pp. 20–22)

First prove the finite-extension assertion. To apply it over the algebraic closure,
adjoin the tuple coordinates, use the lemma, then extend the resulting lattice bases.
The gauge is obtained from those bases.
-/

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility
open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit
open LeanK6.GroundField Module

/-- Lemma 5.3 for a tuple of mixed tensors in coordinates. The finite
extension carries full lattices for all the spaces simultaneously. -/
theorem lemma_5_3 {I J : Type*} [Fintype I] [Fintype J] (d : I → ℕ) (s t : J → List I)
    {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Algebra (Padic p) k]
    [FiniteDimensional (Padic p) k] (ι : k →ₐ[Padic p] PadicAlgCl p)
    (x : Coefficient d s t → k) (h : Diagrams d s t p (ι ∘ x)) :
    let _ := ι.toRingHom.toAlgebra
    ∃ E : IntermediateField k (PadicAlgCl p), FiniteDimensional k E ∧
      ∃ b : ∀ i, Basis (Fin (d i)) E (Fin (d i) → E),
        (∀ i, IsFull ((integers p).comap E.val.toRingHom) (b i)) ∧
        ∀ y, inBasis d s t (algebraMap k E ∘ x) b y ∈ (integers p).comap E.val.toRingHom := by
  let V := fun i => Fin (d i) → k
  let b : TensorLattice.SetOfBases k d V := fun i => Pi.basisFun k (Fin (d i))
  let T := TensorLattice.tensor b s t x
  have eq : TensorLattice.coordinates b s t T = x := TensorLattice.coordinates_tensor b s t x
  have hi : TensorLattice.Integral (baseRing ι) s t T :=
    (TensorLattice.integral_iff_diagrams ι b s t T).mpr (by rw [eq]; exact h)
  let _ := ι.toRingHom.toAlgebra
  obtain ⟨E,hE,_,B⟩ := TensorLattice.finite_lattices (baseRing ι)
    (TensorLattice.over_baseRing ι) s t T hi ι
  have hd : TensorLattice.ranks k V = d := by funext i; simp [TensorLattice.ranks,V]
  rw [hd] at B
  refine ⟨E,hE,?_⟩
  rw [← eq]
  exact (TensorLattice.full_iff_coordinates _ b s t T).mp B

namespace OrbitClosure
variable {I J : Type*} (d : I → ℕ) (s t : J → List I)
variable {K L : Type*} [Field K] [Field L]
    (b : ∀ i, Basis (Fin (d i)) K (Fin (d i) → K))

/-- The rows of the forward matrix are coordinate functionals.
The columns of the inverse matrix are the basis vectors themselves. -/
def basisGauge : GaugeIndex d → K
  | ⟨i,true,j,k⟩ => (b i).repr (Pi.single k 1) j
  | ⟨i,false,j,k⟩ => b i k j

theorem basisGauge_ok : IsGauge d (basisGauge d b) := by
  intro i f
  have he : matrixAt d (basisGauge d b) i false * matrixAt d (basisGauge d b) i true = 1 := by
    ext j k
    simpa only [matrixAt,Matrix.mul_apply,Matrix.one_apply,Matrix.of_apply,basisGauge,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm,Pi.single_apply,eq_comm]
      using congrFun ((b i).sum_repr (Pi.single k 1)) j
  cases f
  · exact he
  · exact mul_eq_one_comm.mp he

/-- Extend both matrices entry by entry along the field embedding. -/
theorem map_basisGauge (ρ : K →+* L) : IsGauge d (ρ ∘ basisGauge d b) := by
  intro i f
  have he := congrArg ρ.mapMatrix (basisGauge_ok d b i f)
  rw [map_mul,map_one] at he
  exact he

/-- The columns of the extended inverse matrix are the images of the given basis vectors.
They form a basis of the extended lattice. -/
theorem extended_columns (ρ : K →+* L) (i : I) (j k : Fin (d i)) :
    latticeBasis d (map_basisGauge d b ρ) i j k = ρ (b i j k) := by
  rw [latticeBasis_column]
  rfl

/-- Both the input and output factors in the tensor change of coordinates
come from the original lattice basis. The proof uses its columns and the
dual coordinate functionals after extension. -/
theorem extended_coefficients (ρ : K →+* L) (x : Coefficient d s t → K)
    (y : Coefficient d s t) :
    inBasis d s t (ρ ∘ x) (latticeBasis d (map_basisGauge d b ρ)) y =
      ρ (inBasis d s t x b y) := by
  have hr (i : I) (j k : Fin (d i)) :
      (latticeBasis d (map_basisGauge d b ρ) i).repr (Pi.single j 1) k =
        ρ ((b i).repr (Pi.single j 1) k) := by
    rw [latticeBasis_repr]
    simp [matrixAt,basisGauge]
  simp only [inBasis,hr,extended_columns,map_sum,map_prod,map_mul,Function.comp_apply]

/-- Extend the finite-extension bases to the larger valuation ring. -/
theorem extend_lattices (ρ : K →+* L) (O : ValuationSubring L)
    (x : Coefficient d s t → K)
    (hx : ∀ y, inBasis d s t x b y ∈ O.comap ρ) :
    ∃ (g : GaugeIndex d → L) (hg : IsGauge d g),
      (∀ i, IsFull O (latticeBasis d hg i)) ∧
      (∀ i j k, latticeBasis d hg i j k = ρ (b i j k)) ∧
      ∀ y, transformed d s t (ρ ∘ x) g y ∈ O := by
  refine ⟨_,map_basisGauge d b ρ,fun i => span_full _ _,extended_columns d b ρ,fun y => ?_⟩
  rw [← inBasis_eq d s t _ (map_basisGauge d b ρ),extended_coefficients]
  exact hx y

end OrbitClosure

/-- First paragraph of p. 22. Adjoin the finite tuple of coordinates, apply
Lemma 5.3 there, and use the lattice bases obtained over its finite extension
to give an integral gauge over the chosen algebraic closure. -/
theorem finite_gauge {I J : Type*} [Fintype I] [Fintype J] (d : I → ℕ) (s t : J → List I)
    (p : ℕ) [Fact p.Prime] (a : Coefficient d s t → PadicAlgCl p)
    (h : Diagrams d s t p a) :
    ∃ g : GaugeIndex d → PadicAlgCl p, IsGauge d g ∧
      ∀ i, transformed d s t a g i ∈ integers p := by
  obtain ⟨k,hk,x,hx⟩ := finite_coordinates (Padic p) a
  rw [← hx] at h ⊢
  let _ := k.val.toRingHom.toAlgebra
  obtain ⟨E,hE,b,_,hi⟩ := lemma_5_3 d s t k.val x h
  obtain ⟨g,hg,_,_,hint⟩ := OrbitClosure.extend_lattices d s t b E.val.toRingHom
    (integers p) (algebraMap k E ∘ x) hi
  have he : E.val.toRingHom ∘ (algebraMap k E ∘ x) = k.val ∘ x :=
    funext fun i => E.val.commutes _
  rw [he] at hint
  exact ⟨g,hg,hint⟩

end LeanK6.Divisibility
