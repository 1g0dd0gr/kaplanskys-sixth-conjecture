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

public import LeanK6.InvariantTensors.TensorOrbits.Group

/-! # The functor of points of the split general linear group -/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors.Orbit.Split
open MvPolynomial
variable {I : Type*} [Fintype I] (d : I → ℕ)
    {R S D : Type*} [CommRing R] [CommRing S] [CommRing D]

def substitute (φ : S →+* D) (ψ : Coord d R →+* D) : Polys d S →+* D :=
  eval₂Hom φ (forward d (ψ ∘ entries d R))

theorem substitute_matrix (φ : S →+* D) (ψ : Coord d R →+* D) (i : I) :
    (substitute d φ ψ).mapMatrix (matrix d S i) = ψ.mapMatrix (universal d R i) := by
  ext j k
  change eval₂Hom φ (forward d (ψ ∘ entries d R)) (X ⟨i,j,k⟩) = _
  rw [eval₂Hom_X']
  rfl

theorem substitute_unit (φ : S →+* D) (ψ : Coord d R →+* D) :
    IsUnit (substitute d φ ψ (denominator d S)) := by
  have he : substitute d φ ψ (denominator d S) =
      ψ (algebraMap (Polys d R) (Coord d R) (denominator d R)) := by
    simp only [denominator,map_prod,RingHom.map_det,substitute_matrix,universal]
    apply Finset.prod_congr rfl
    intro i _
    exact (ψ.map_det (universal d R i)).symm
  rw [he]
  exact (IsLocalization.Away.algebraMap_isUnit _).map ψ

/-- Extend evaluation of coefficients while keeping the same matrices. -/
def changeBase (φ : S →+* D) (ψ : Coord d R →+* D) : Coord d S →+* D :=
  IsLocalization.Away.lift _ (substitute_unit d φ ψ)

theorem changeBase_poly (φ : S →+* D) (ψ : Coord d R →+* D) (P : Polys d S) :
    changeBase d φ ψ (algebraMap (Polys d S) _ P) = substitute d φ ψ P :=
  IsLocalization.Away.lift_eq _ _ _

theorem changeBase_inc (φ : S →+* D) (ψ : Coord d R →+* D) :
    (changeBase d φ ψ).comp (inc d S) = φ := by
  apply RingHom.ext
  intro x
  rw [RingHom.comp_apply,inc,RingHom.comp_apply,changeBase_poly,substitute,eval₂Hom_C]

theorem changeBase_universal (φ : S →+* D) (ψ : Coord d R →+* D) (i : I) :
    (changeBase d φ ψ).mapMatrix (universal d S i) = ψ.mapMatrix (universal d R i) := by
  rw [← substitute_matrix d φ ψ]
  ext u v
  exact changeBase_poly d φ ψ (matrix d S i u v)

theorem changeBase_entries (φ : S →+* D) (ψ : Coord d R →+* D) :
    changeBase d φ ψ ∘ entries d S = ψ ∘ entries d R := by
  funext ⟨i,b,j,k⟩
  cases b
  · have h : (changeBase d φ ψ).mapMatrix (universal d S i)⁻¹ =
        ψ.mapMatrix (universal d R i)⁻¹ := by
      apply Matrix.right_inv_eq_right_inv (A := ψ.mapMatrix (universal d R i))
      · rw [← changeBase_universal d φ ψ,← map_mul,
          Matrix.mul_nonsing_inv _ (det_unit d S i),map_one]
      · rw [← map_mul,Matrix.mul_nonsing_inv _ (det_unit d R i),map_one]
    exact congrArg (fun M => M j k) h
  · exact congrArg (fun M => M j k) (changeBase_universal d φ ψ i)

end LeanK6.IntegralTensors.Orbit.Split
