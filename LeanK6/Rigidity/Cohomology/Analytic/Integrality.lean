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

public import LeanK6.Rigidity.Cohomology.Analytic.Affine
public import LeanK6.Rigidity.Cohomology.TopologicalCohomology
public import LeanK6.Rigidity.Cohomology.Monodromy
public import LeanK6.Rigidity.Cohomology.Constant
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.SchemeModel
public import LeanK6.Rigidity.ResolutionOfPairs.ProjectiveEmbedding

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6. The integrality criterion for local systems on a smooth affine
variety with finite monodromy along the boundary.

The domain of the local system is the space of complex characters of the
affine coordinate algebra. Its identification with complex scheme points
is given by K6Analytic.characterHomeo. The ambient space is the space of
complex points of the projective scheme, endowed with the affine chart
topology. The cohomological hypothesis concerns the output of the
unshifted Deligne construction in the derived category.
-/

noncomputable section

namespace LeanK6.PeriodMaps.Sphere.Geo

open CategoryTheory AlgebraicGeometry LeanK6.SphereDescent
open LocalSystems.Common LocalSystems.Edge SNC Derived
open scoped Classical

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option synthInstance.maxSize 5700
set_option maxRecDepth 5600

/-- Integrality criterion for irreducible local systems on smooth affine schemes. -/
def BettiIntegrality : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A],
    IsIntegral (AnalyticPoints.affine A) → Smooth (AnalyticPoints.base A) →
    PathConnectedSpace (Character A) →
    ∀ (Z : Scheme.{0}) (π : Z ⟶ AnalyticPoints.affine ℂ) (m : ℕ),
    IsProper π → ResolutionCharts.HasProjectiveEmbedding π → SmoothOfRelativeDimension m π →
    ∀ (U : AnalyticPoints.Chart π A), DenseRange U.ι →
    ∀ (D : Z.IdealSheafData), D.IsSncBoundary → (D.support : Set Z) = (Set.range U.ι)ᶜ →
    CompactSpace (AnalyticPoints.Point π) → DenseRange U.param →
    let j : C(Character A, AnalyticPoints.Point π) := ⟨U.param, U.param_continuous⟩
    ∀ (o : Character A) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      [Nontrivial V] (I : Type) (W : Atlas.Charts (Character A) (V ≃ₗ[ℂ] V) I),
    let E := W.changeGroup (endZero ℂ V)
    let ρ := Changes.algebra W o
    ConstantOnCharts (localSystem W) V → ConstantOnCharts (localSystem E) (TraceFree ℂ V) →
    Constituent.Extension.Irreducible ρ → (Set.range (Adjoint.detChar ρ)).Finite →
    FiniteAtBoundary j W → FiniteAtBoundary j E →
    (Nonempty (Boundary j m) ∧ ∀ R : Boundary j m, R.PeriodClasses E) → ProjectiveForm ρ

end LeanK6.PeriodMaps.Sphere.Geo
