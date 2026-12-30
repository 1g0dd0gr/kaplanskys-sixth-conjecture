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

public import LeanK6.Rigidity.Cohomology.Analytic.Point
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.SchemeModel

@[expose] public section

/-!
# Normalized coordinates on the complex points of the compactification

A nonempty pivot chart has the same coordinate ring on the graph and
on the scheme. The affine opens cover the scheme. The point formula
identifies the normalized entries with the affine chart coordinates,
and the open embedding of the original quotient is respected.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

open LeanK6.ProjectiveChart Algebraic LinearSystem
open AlgebraicGeometry CategoryTheory
open scoped Classical

variable {α : Type*} {p : List α} {h : 3 ≤ p.length}
    {D : InitialCompactification p h}

abbrev ResolvedCompactification.pivotIdeal (R : ResolvedCompactification D) (k : R.L.Index) :=
  ResolutionCharts.chartIdeal ℂ (sphereFamily R.L) k

abbrev ResolvedCompactification.pivotRing (R : ResolvedCompactification D) (k : R.L.Index) :=
  MvPolynomial R.L.Index ℂ ⧸ R.pivotIdeal k

abbrev ResolvedCompactification.hasPivot (R : ResolvedCompactification D) (k : R.L.Index) :=
  (patchImage k (projectiveClosure R.L.coordinates)).Nonempty

structure SchemeCoordinates (R : ResolvedCompactification D) where
  toPoint : R.L.Space → AnalyticPoints.Point R.π
  ι : ∀ (k : R.L.Index) (_ : R.hasPivot k), Spec (CommRingCat.of (R.pivotRing k)) ⟶ R.Z
  immersion : ∀ k (h : R.hasPivot k), IsOpenImmersion (ι k h)
  base : ∀ k (h : R.hasPivot k), ι k h ≫ R.π =
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (R.pivotRing k)))
  cover : ∀ z : R.Z, ∃ k, ∃ h : R.hasPivot k, z ∈ Set.range (ι k h)
  value : ∀ k (h : R.hasPivot k) (y : R.L.Space), y.val k k ≠ 0 →
    ∀ hx : R.L.pivotVec k y ∈ MvPolynomial.zeroLocus ℂ (R.pivotIdeal k),
      (toPoint y).val =
        ResolutionCharts.pointOfZero (R.pivotIdeal k) (R.L.pivotVec k y) hx ≫ ι k h
  boundary : ∀ (y : R.L.Space) (t : PrimeSpectrum ℂ),
    (toPoint y).val t ∈ Set.range R.j ↔ y ∈ Set.range R.L.includeX
  affine : ∀ x, (toPoint (R.L.includeX x)).val =
    Spec.map (CommRingCat.ofHom (sphereInvariantHomeo p h x).toRingHom) ≫ R.j

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
