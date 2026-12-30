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

public import LeanK6.Rigidity.ResolutionOfPairs.RelativeResolution
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.SchemeModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Resolution of the framed spherical quotient

The affine smoothness theorem for finite free quotients and connectedness
identify the initial projective model of the variety in §4.6. The resulting
regular functions supply a linear system on that model. On the closure,
the polynomial normal-crossing charts give the holomorphic transverse discs.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

open LeanK6.SphereDescent Algebraic LinearSystem
open scoped Classical

variable {α : Type*} {p : List α} {h : 3 ≤ p.length}

open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData

/-- The framed quotient construction using resolution of singularities
and principalization of the boundary ideal. -/
theorem resolvedCompactification_of_hironaka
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
    (D : InitialCompactification p h) : Nonempty (ResolvedCompactification D) :=
  resolvedCompactification_of_center
    (fun {_} _ π _ => ResolutionCharts.exists_resolution_center_of_hironaka π
      desingularize principalize) D

theorem logModel_of_hironaka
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
    (p : List α) (h : 3 ≤ p.length) : LogModel p h := by
  obtain ⟨R⟩ := resolvedCompactification_of_hironaka desingularize principalize
    (initialCompactification p h)
  exact R.logModel

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
