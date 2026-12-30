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

public import LeanK6.Rigidity.ResolutionOfPairs.ProjectiveRealization
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.CompatibleModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Projectivity of the sphere compactification over ℂ. -/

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

theorem exists_projectiveCoordinates_of_center
    (resolve : ∀ {Y : Scheme.{0}} [IsIntegral Y] (π : Y ⟶ Spec (CommRingCat.of ℂ))
      [IsProper π] (V : Y.Opens), (V : Set Y).Nonempty → V ≤ π.smoothLocus →
        ∃ J : Y.IdealSheafData, (∀ y ∈ V, y ∉ J.support) ∧
          ∃ (E : J.blowUp.IdealSheafData) (m : ℕ),
            (∀ z : J.blowUp, z ∈ E.support ↔ J.blowUpπ z ∉ V) ∧
            E.IsSncBoundary ∧ SmoothOfRelativeDimension m (J.blowUpπ ≫ π))
    (D : InitialCompactification p h) : ∃ R : ResolvedCompactification D,
        ResolutionCharts.HasProjectiveEmbedding R.π ∧ Nonempty (SchemeCoordinates R) := by
  have := invariant_domain p h
  let q := IsScalarTower.toAlgHom ℂ (invariantRing p h) (FractionRing (invariantRing p h))
  have hq : Function.Injective q := IsFractionRing.injective _ _
  obtain ⟨R,⟨C⟩⟩ := exists_atlas_of_center resolve D
  have : IsProper R.π := R.proper
  exact ⟨R,ResolutionCharts.ProjectiveAtlas.projective C,R.coordinates_of_atlas hq C⟩

/-- The framed quotient construction using resolution of singularities
and principalization of the boundary ideal. -/
theorem exists_projectiveCoordinates_of_hironaka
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
    (D : InitialCompactification p h) : ∃ R : ResolvedCompactification D,
        ResolutionCharts.HasProjectiveEmbedding R.π ∧ Nonempty (SchemeCoordinates R) :=
  exists_projectiveCoordinates_of_center
    (fun {_} _ π _ => ResolutionCharts.exists_resolution_center_of_hironaka π
      desingularize principalize) D

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
