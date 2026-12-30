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

public import LeanK6.Rigidity.ResolutionOfPairs.CompatibleCompactification
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.Gluing
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.RelativeModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Simultaneous compactification and compatible scheme-valued coordinates

One resolution provides the simple normal-crossing boundary, the
polynomial charts used in the inverse function theorem, and a map to
the complex points of the resulting scheme given in every affine chart
by the corresponding normalized coordinate vector.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

open LeanK6.SphereDescent LeanK6.ProjectiveChart Algebraic LinearSystem
open AlgebraicGeometry CategoryTheory
open scoped Classical

set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 7600
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {α : Type*} {p : List α} {h : 3 ≤ p.length}

theorem exists_atlas_of_center
    (resolve : ∀ {Y : Scheme.{0}} [IsIntegral Y] (π : Y ⟶ Spec (CommRingCat.of ℂ))
      [IsProper π] (V : Y.Opens), (V : Set Y).Nonempty → V ≤ π.smoothLocus →
        ∃ J : Y.IdealSheafData, (∀ y ∈ V, y ∉ J.support) ∧
          ∃ (E : J.blowUp.IdealSheafData) (m : ℕ),
            (∀ z : J.blowUp, z ∈ E.support ↔ J.blowUpπ z ∉ V) ∧
            E.IsSncBoundary ∧ SmoothOfRelativeDimension m (J.blowUpπ ≫ π))
    (D : InitialCompactification p h) :
    letI := invariant_domain p h
    let q := IsScalarTower.toAlgHom ℂ (invariantRing p h) (FractionRing (invariantRing p h))
    ∃ R : ResolvedCompactification D, Nonempty (R.Atlas q) := by
  have := Algebraic.invariantSmooth p h
  have := invariant_domain p h
  have : Algebra.FiniteType ℂ (invariantRing p h) := Algebra.FiniteType.of_finitePresentation
  let q := IsScalarTower.toAlgHom ℂ (invariantRing p h) (FractionRing (invariantRing p h))
  have hq : Function.Injective q := IsFractionRing.injective _ _
  obtain ⟨Z,π,j,E,n,m,g,hp,hs,hj,hd,hπ,he,hc,hg,⟨C⟩⟩ :=
    ResolutionCharts.affine_model_and_atlas_of_resolution resolve
      (unitCoordinates D) none rfl (unitCoordinates_gen D)
  let L := ofSections D g hg
  have heq := patchImage_resolution L hg
  have presented (i : L.Index) (x : L.Index → ℂ)
      (hx : x ∈ MvPolynomial.zeroLocus ℂ (ResolutionCharts.chartIdeal ℂ (sphereFamily L) i)) :
      ResolutionCharts.IsPresentedChart π E (ResolutionCharts.chartIdeal ℂ (sphereFamily L) i)
        (MvPolynomial.X (none,i.2)) := by
    obtain ⟨h₁,h₂⟩ := ResolutionCharts.pivot_ne q hq (unitCoordinates D) g i.1 i.2 x hx
    refine C.presented i ?_
    rw [ResolutionCharts.productFamily, map_mul]
    exact mul_ne_zero h₁ h₂
  have hnonempty (k : L.Index)
      (hk : (patchImage k (projectiveClosure L.coordinates)).Nonempty) :
      ResolutionCharts.IsPresentedChart π E (ResolutionCharts.chartIdeal ℂ (sphereFamily L) k)
        (MvPolynomial.X (none,k.2)) := by
    obtain ⟨x,hx⟩ := hk
    rw [heq k] at hx
    exact presented k x hx
  have patches := polynomialPatches_of_resolution L hg m
    (fun i l x hx => (presented (i,l) x hx).polynomialSNCAt m he x hx)
  let A := fun b => (patches b).some
  let I := fun b => ((A b).exists_inverse).some
  let R : ResolvedCompactification D :=
    ⟨Z,π,j,E,m,L,hp,hs,hj,hd,hπ,he,hc,heq,hnonempty,patches,
      L.buildBoundary A I,L.buildBoundary_holomorphic A I⟩
  exact ⟨R,⟨C⟩⟩

theorem exists_schemeCoordinates_of_center
    (resolve : ∀ {Y : Scheme.{0}} [IsIntegral Y] (π : Y ⟶ Spec (CommRingCat.of ℂ))
      [IsProper π] (V : Y.Opens), (V : Set Y).Nonempty → V ≤ π.smoothLocus →
        ∃ J : Y.IdealSheafData, (∀ y ∈ V, y ∉ J.support) ∧
          ∃ (E : J.blowUp.IdealSheafData) (m : ℕ),
            (∀ z : J.blowUp, z ∈ E.support ↔ J.blowUpπ z ∉ V) ∧
            E.IsSncBoundary ∧ SmoothOfRelativeDimension m (J.blowUpπ ≫ π))
    (D : InitialCompactification p h) : ∃ R : ResolvedCompactification D, Nonempty (SchemeCoordinates R) := by
  have := invariant_domain p h
  let q := IsScalarTower.toAlgHom ℂ (invariantRing p h) (FractionRing (invariantRing p h))
  have hq : Function.Injective q := IsFractionRing.injective _ _
  obtain ⟨R,⟨C⟩⟩ := exists_atlas_of_center resolve D
  exact ⟨R,R.coordinates_of_atlas hq C⟩

/-- The framed quotient construction using resolution of singularities
and principalization of the boundary ideal. -/
theorem exists_schemeCoordinates_of_hironaka
    (desingularize : ∀ (X : AlgScheme ℂ) [IsIntegral X.left],
      ∃ D : X.left.IdealSheafData,
        (D.support : Set X.left) = X.left.singularLocus ∧ AlgebraicGeometry.IsRegular D.blowUp)
    (principalize : ∀ (X : AlgScheme ℂ) [Smooth X.hom] (W : X.left.IdealSheafData),
      IsNowhereDense (W.support : Set X.left) →
        ∃ S : Scheme.BlowUpSequence X.left,
          (∀ i : Fin S.length, AlgebraicGeometry.IsRegular (S.center i).subscheme) ∧ AlgebraicGeometry.IsRegular S.last ∧
          (∀ i : Fin S.length, ∀ x ∈ (S.center i).support,
            S.stageMap i.castSucc x ∈ W.support) ∧
          (W.comap S.composite).radical.IsInvertible ∧
          (W.comap S.composite).radical.IsSncBoundary)
    (D : InitialCompactification p h) : ∃ R : ResolvedCompactification D, Nonempty (SchemeCoordinates R) :=
  exists_schemeCoordinates_of_center
    (fun {_} _ π _ => ResolutionCharts.exists_resolution_center_of_hironaka π
      desingularize principalize) D

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
