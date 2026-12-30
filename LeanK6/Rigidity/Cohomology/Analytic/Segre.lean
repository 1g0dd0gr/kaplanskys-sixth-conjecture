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

public import LeanK6.Rigidity.Cohomology.Analytic.Topology
public import LeanK6.Rigidity.Cohomology.Analytic.AlgebraicSet
public import LeanK6.Rigidity.Cohomology.Analytic.Density
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.SchemeCoordinates

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Every normalized pivot chart of the projective graph gives an open
embedding into the analytic space of complex points of the resolved
scheme. The scheme cover gives surjectivity of the resulting local
homeomorphism.
-/

noncomputable section

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

open LeanK6.ProjectiveChart LeanK6.SphereDescent Algebraic LinearSystem
open AlgebraicGeometry CategoryTheory Topology
open scoped Classical

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option synthInstance.maxSize 5800
set_option maxRecDepth 5800

variable {α : Type*} {p : List α} {h : 3 ≤ p.length} {D : InitialCompactification p h}
  {R : ResolvedCompactification D}

namespace ResolvedCompactification

variable (R : ResolvedCompactification D)

abbrev pivotDomain (k : R.L.Index) : Set R.L.Space :=
  patchDomain k (projectiveClosure R.L.coordinates)

theorem pivot_possible (k : R.L.Index) (y : R.L.Space) (hy : y ∈ R.pivotDomain k) :
    R.hasPivot k :=
  ⟨R.L.pivotVec k y, y.val, y.property, hy, rfl⟩

def normalized (k : R.L.Index) :
    ↥(R.pivotDomain k) ≃ₜ ↥(MvPolynomial.zeroLocus ℂ (R.pivotIdeal k)) :=
  (patchHomeomorph k (projectiveClosure_subset R.L.coordinates)).trans
    (Homeomorph.setCongr (R.equations k))

def pivotCharacters (k : R.L.Index) : ↥(R.pivotDomain k) ≃ₜ Character (R.pivotRing k) :=
  (R.normalized k).trans (AnalyticPoints.zeroHomeo (R.pivotIdeal k))

end ResolvedCompactification

namespace SchemeCoordinates

variable (C : SchemeCoordinates R)

def chart (k : R.L.Index) (hk : R.hasPivot k) : AnalyticPoints.Chart R.π (R.pivotRing k) :=
  ⟨C.ι k hk, C.immersion k hk, C.base k hk⟩

theorem pivot_value (k : R.L.Index) (hk : R.hasPivot k) (y : ↥(R.pivotDomain k)) :
    C.toPoint y.val = (C.chart k hk).param (R.pivotCharacters k y) := by
  apply Subtype.ext
  have hz : R.L.pivotVec k y.val ∈ MvPolynomial.zeroLocus ℂ (R.pivotIdeal k) := by
    rw [← show patchImage k (projectiveClosure R.L.coordinates) =
      MvPolynomial.zeroLocus ℂ (R.pivotIdeal k) from R.equations k]
    exact ⟨y.val.val, y.val.property, y.property, rfl⟩
  exact C.value k hk y.val y.property hz

theorem open_pivot (k : R.L.Index) (hk : R.hasPivot k) :
    IsOpenEmbedding ((R.pivotDomain k).domRestrict C.toPoint) := by
  have eq : (R.pivotDomain k).domRestrict C.toPoint =
      (C.chart k hk).param ∘ R.pivotCharacters k := funext (C.pivot_value k hk)
  rw [eq]
  exact (C.chart k hk).param_embedding.comp (R.pivotCharacters k).isOpenEmbedding

theorem local_homeomorph : IsLocalHomeomorph C.toPoint := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro y
  obtain ⟨k, hk⟩ := exists_pivot (projectiveClosure_subset R.L.coordinates y.property)
  exact ⟨R.pivotDomain k, (isOpen_patchDomain k _).mem_nhds hk,
    C.open_pivot k (R.pivot_possible k y hk)⟩

theorem point_surjective : Function.Surjective C.toPoint := by
  intro u
  obtain ⟨k, hk, hmem⟩ := C.cover (u.val (IsLocalRing.closedPoint ℂ))
  obtain ⟨χ, eq⟩ := ((C.chart k hk).param_range u).mpr hmem
  obtain ⟨x, rfl⟩ := (R.pivotCharacters k).surjective χ
  exact ⟨x.val, (C.pivot_value k hk x).trans eq⟩

end SchemeCoordinates
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
