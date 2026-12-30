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

public import LeanK6.InvariantTensors.TensorOrbits.Constant
public import LeanK6.InvariantTensors.TensorOrbits.Obtain
public import LeanK6.InvariantTensors.Contractions.SpecialFiber
public import LeanK6.InvariantTensors.InvariantProjection.Defined
public import LeanK6.InvariantTensors.TensorOrbits.Lattice

/-! # Nonempty special fibre and an integral gauge (§5.3) -/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors.Orbit
open LeanK6.GroundField MvPolynomial Split

variable {I J : Type*} [Fintype I] [Fintype J] (d : I → ℕ) (s t : J → List I)
    {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (Padic p) K]
    [Algebra (PadicInt p) K] [IsScalarTower (PadicInt p) (Padic p) K]
    [FiniteDimensional (Padic p) K] (ι : K →ₐ[Padic p] PadicAlgCl p)
    (a : Coefficient d s t → K)

/-- The polynomial representing the inverse of a uniformizer would give
a scalar invariant class. Power lifting and polarization exclude it. -/
theorem uniformizer_nonunit (h : Diagrams d s t p (ι ∘ a))
    (π : baseRing ι) (hπ : Irreducible π) :
    ¬ IsUnit (algebraMap (baseRing ι) (model d s t (baseRing ι) a) π) := by
  intro hu
  have hD := base_dvr ι
  have hK : Infinite K := Infinite.of_injective (algebraMap (Padic p) K) (algebraMap (Padic p) K).injective
  obtain ⟨P,hP⟩ := constant_inverse d s t (baseRing ι) a ι.toRingHom π hu
  let c := (algebraMap (baseRing ι) K π)⁻¹
  have he : ι c = (ι (algebraMap (baseRing ι) K π))⁻¹ := map_inv₀ ι _
  obtain ⟨m,Q,hm,hQ,hc⟩ := power_lift_base ι d s t a P c
    (fun g hg => (hP g hg).trans he.symm)
  let Q' := MvPolynomial.map (into_integers ι) Q
  have heval (x : Coefficient d s t → PadicAlgCl p) :
      atTuple p x Q' =
        eval₂Hom (ι.toRingHom.comp (algebraMap (baseRing ι) K)) x Q := by
    rw [atTuple,show Q' = MvPolynomial.map (into_integers ι) Q from rfl,eval₂Hom_map_hom]
    rfl
  have hfix : Fixed (action p d s t) Q' := by
    apply fixed_of_values
    intro x g hg
    rw [heval,heval,hQ _ g hg]
  have hpow := invariants_of_contractions d s t p (ι ∘ a) h Q' hfix
  have hec := hc (identity d _) (identity_ok d)
  rw [transformed_id] at hec
  rw [heval,hec] at hpow
  apply inverse_outside ι hπ.ne_zero hπ.not_isUnit
  change (ι (algebraMap (baseRing ι) K π))⁻¹ ∈ integers p
  rw [← he,integral_iff,LeanK6.IntegralTensors.local_iff]
  by_cases h0 : ι c = 0
  · exact Or.inl h0
  right
  have hn := hpow.resolve_left (pow_ne_zero _ h0)
  rw [(finiteValue_normalized p).pow h0] at hn
  exact nonneg_of_mul_nonneg_right hn (Nat.cast_pos.mpr hm)

/-- The point supplied by the curve argument lies in the generic orbit. -/
theorem gauge_of_finite_base (h : Diagrams d s t p (ι ∘ a)) :
    ∃ g : GaugeIndex d → PadicAlgCl p, IsGauge d g ∧
      ∀ i, transformed d s t (ι ∘ a) g i ∈ integers p := by
  have hD := base_dvr ι
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (baseRing ι)
  exact obtain_gauge d s t ι a π hπ (uniformizer_nonunit d s t ι a h π hπ)

/-- Adjoin the finitely many coordinates before choosing the lattices. -/
theorem finite_gauge (p : ℕ) [Fact p.Prime] (a : Coefficient d s t → PadicAlgCl p)
    (h : Diagrams d s t p a) :
    ∃ g : GaugeIndex d → PadicAlgCl p, IsGauge d g ∧
      ∀ i, transformed d s t a g i ∈ integers p := by
  obtain ⟨K,hK,b,hb⟩ := finite_coordinates (Padic p) a
  let _ := ((algebraMap (Padic p) K).comp (algebraMap (PadicInt p) (Padic p))).toAlgebra
  have hT : IsScalarTower (PadicInt p) (Padic p) K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [← hb] at h ⊢
  exact gauge_of_finite_base d s t K.val b h

/-- Full lattice bases over the chosen algebraic closure, including
all inputs and outputs of each operation in a single gauge. -/
theorem finite_lattice (p : ℕ) [Fact p.Prime] (a : Coefficient d s t → PadicAlgCl p)
    (h : Diagrams d s t p a) :
    ∃ b : ∀ i, Module.Basis (Fin (d i)) (PadicAlgCl p) (Fin (d i) → PadicAlgCl p),
      ∀ x, inBasis d s t a b x ∈ integers p := by
  obtain ⟨g,hg,hgi⟩ := finite_gauge d s t p a h
  exact ⟨latticeBasis d hg,fun x => (inBasis_eq d s t a hg x).symm ▸ hgi x⟩

/-- The finite extension version of the lemma. The algebra structure
on the fixed closure comes from the specified embedding. -/
theorem finite_lattice_extension (h : Diagrams d s t p (ι ∘ a)) :
    let _ := ι.toRingHom.toAlgebra
    ∃ E : IntermediateField K (PadicAlgCl p), FiniteDimensional K E ∧
      ∃ b : ∀ i, Module.Basis (Fin (d i)) E (Fin (d i) → E),
        (∀ i, IsFull ((integers p).comap E.val.toRingHom) (b i)) ∧
        ∀ x, inBasis d s t (algebraMap K E ∘ a) b x ∈ (integers p).comap E.val.toRingHom := by
  let _ := ι.toRingHom.toAlgebra
  have ht : IsScalarTower (Padic p) K (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq fun r => (ι.commutes r).symm
  have ha : Algebra.IsAlgebraic K (PadicAlgCl p) :=
    Algebra.IsAlgebraic.tower_top (K := Padic p) K
  obtain ⟨g,hg,hi⟩ := gauge_of_finite_base d s t ι a h
  exact finite_extension_of_gauge d s t a g hg hi

end LeanK6.IntegralTensors.Orbit
