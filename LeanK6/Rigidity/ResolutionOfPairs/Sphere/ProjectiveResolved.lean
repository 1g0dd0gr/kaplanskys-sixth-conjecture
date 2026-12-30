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

public import LeanK6.Rigidity.ResolutionOfPairs.Compactification
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.ProjectiveModel
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.LogModel

@[expose] public section

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

open Algebraic

variable {α : Type*} {p : List α} {h : 3 ≤ p.length}

/-- The resolved sphere compactification with its compatible affine
chart maps and agreement on the original framed quotient. -/
theorem exists_projectiveCoordinates (D : InitialCompactification p h) :
    ∃ R : ResolvedCompactification D,
      ResolutionCharts.HasProjectiveEmbedding R.π ∧ Nonempty (SchemeCoordinates R) :=
  exists_projectiveCoordinates_of_center
    (fun {_} _ π _ => ResolutionCharts.exists_resolution_center π) D

open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts SNC LocalSystems.Edge
open scoped Classical

/-- The projective compactification used in §4.6 and its punctured
neighborhoods. The linear system, simple normal-crossing atlas, and
paths for the given markings are all obtained from the same scheme. -/
theorem smooth_projective_compactification (p : List α) (h : 3 ≤ p.length) :
    ∃ R : ResolvedCompactification (initialCompactification p h),
      ResolutionCharts.HasProjectiveEmbedding R.π ∧ Nonempty (SchemeCoordinates R) ∧
      Transverse p h R.charts ∧ ∀ y : Special.SL (Fin p.length),
        Seen R.L.includeX (sphereBase p h y) (aroundSet p (framedSpherePush p h y)) := by
  obtain ⟨R,hproj,hcoord⟩ := exists_projectiveCoordinates (initialCompactification p h)
  exact ⟨R,hproj,hcoord,R.L.geometric_arcs R.charts R.holomorphic⟩

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
