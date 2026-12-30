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

public import LeanK6.Rigidity.Cohomology.Analytic.Segre

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The analytic points of the resolved scheme are homeomorphic to the
projective graph compactification. The homeomorphism agrees on the
open variety with the map from the affine coordinate algebra.
-/

noncomputable section

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

open LeanK6.ProjectiveChart LeanK6.SphereDescent Algebraic LinearSystem
open AlgebraicGeometry CategoryTheory Topology
open scoped Classical

set_option maxHeartbeats 1020000
set_option synthInstance.maxHeartbeats 155000
set_option synthInstance.maxSize 5800
set_option maxRecDepth 5800

variable {α : Type*} {p : List α} {h : 3 ≤ p.length} {D : InitialCompactification p h}
  {R : ResolvedCompactification D}

namespace ResolvedCompactification

variable (R : ResolvedCompactification D)

def affineChart : AnalyticPoints.Chart R.π (invariantRing p h) :=
  ⟨R.j, R.immersion, R.base⟩

def analyticInclusion : C(Character (invariantRing p h), AnalyticPoints.Point R.π) :=
  ⟨R.affineChart.param, R.affineChart.param_continuous⟩

theorem analyticInclusion_open : IsOpenEmbedding R.analyticInclusion :=
  R.affineChart.param_embedding

end ResolvedCompactification

namespace SchemeCoordinates

variable (C : SchemeCoordinates R)

theorem affine_point (x : SphereSpace p h) :
    C.toPoint (R.L.includeX x) = R.analyticInclusion (sphereInvariantHomeo p h x) :=
  Subtype.ext (C.affine x)

theorem point_injective : Function.Injective C.toPoint := by
  obtain ⟨_, _, dense, _⟩ := R.L.proper_model
  refine AnalyticPoints.injective_on_dense_fibers C.local_homeomorph dense ?_
  rintro _ ⟨x, rfl⟩ y eq
  have hy : y ∈ Set.range R.L.includeX := by
    rw [← C.boundary y (IsLocalRing.closedPoint ℂ), ← eq, C.boundary]
    exact ⟨x, rfl⟩
  obtain ⟨w, rfl⟩ := hy
  rw [C.affine_point, C.affine_point] at eq
  exact congrArg R.L.includeX ((sphereInvariantHomeo p h).injective
    (R.analyticInclusion_open.injective eq))

def pointHomeo : R.L.Space ≃ₜ AnalyticPoints.Point R.π :=
  C.local_homeomorph.toHomeomorphOfBijective ⟨C.point_injective, C.point_surjective⟩

theorem pointHomeo_open (x : SphereSpace p h) :
    C.pointHomeo (R.L.includeX x) = R.analyticInclusion (sphereInvariantHomeo p h x) :=
  C.affine_point x

theorem character_square :
    C.pointHomeo.toContinuousMap.comp
      (R.L.includeX.comp (sphereInvariantHomeo p h).symm.toContinuousMap) =
        R.analyticInclusion := by
  apply ContinuousMap.ext
  intro x
  exact (C.pointHomeo_open ((sphereInvariantHomeo p h).symm x)).trans
    (congrArg R.analyticInclusion ((sphereInvariantHomeo p h).apply_symm_apply x))

theorem range_analytic (y : R.L.Space) :
    C.pointHomeo y ∈ Set.range R.analyticInclusion ↔ y ∈ Set.range R.L.includeX :=
  (R.affineChart.param_range (C.pointHomeo y)).trans (C.boundary y _)

end SchemeCoordinates
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
