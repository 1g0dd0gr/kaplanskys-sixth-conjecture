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

public import LeanK6.Rigidity.ResolutionOfPairs.ResolutionCharts
public import LeanK6.Rigidity.ResolutionOfPairs.SchemePoints
public import LeanK6.Rigidity.ResolutionOfPairs.SmoothDomain
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.AnalyticInverse
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.ChartBridge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The smooth compactification of the framed spherical quotient

The affine open immersion, its boundary, and the analytic transverse
discs use one choice of the resolution. Every nonempty pivot chart of
the graph closure is the common zero locus of a presentation of an
affine open of that scheme over ℂ. The distinguished Segre coordinate
cuts out the pullback of its boundary set-theoretically.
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

theorem invariant_domain (p : List α) (h : 3 ≤ p.length) : IsDomain (invariantRing p h) := by
  obtain ⟨hs,hconn,_⟩ := Algebraic.smooth_connected p h
  exact ResolutionCharts.domain_of_smooth_connected
    (id : Character (invariantRing p h) → Character (invariantRing p h))
    Function.surjective_id char_eval_cont

structure ResolvedCompactification (D : InitialCompactification p h) where
  Z : Scheme.{0}
  π : Z ⟶ Spec (CommRingCat.of ℂ)
  j : Spec (CommRingCat.of (invariantRing p h)) ⟶ Z
  E : Z.IdealSheafData
  m : ℕ
  L : LinearSystem p h D
  proper : IsProper π
  smooth : SmoothOfRelativeDimension m π
  immersion : IsOpenImmersion j
  dense : DenseRange j
  base : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℂ (invariantRing p h)))
  snc : E.IsSncBoundary
  support : (E.support : Set Z) = (Set.range j)ᶜ
  equations : ∀ k : L.Index, patchImage k (projectiveClosure L.coordinates) =
    MvPolynomial.zeroLocus ℂ (ResolutionCharts.chartIdeal ℂ (sphereFamily L) k)
  affine : ∀ k : L.Index, (patchImage k (projectiveClosure L.coordinates)).Nonempty →
    ResolutionCharts.IsPresentedChart π E (ResolutionCharts.chartIdeal ℂ (sphereFamily L) k)
      (MvPolynomial.X (none,k.2))
  polynomial : ∀ b : ↥((Set.range L.includeX)ᶜ), Nonempty (L.AlgebraicPatch m b.val)
  charts : SNC.Boundary L.includeX m
  holomorphic : L.Holomorphic charts

/-- The normalized coordinates of a complex point give a point of the
resolved scheme over ℂ. It lies in the embedded affine variety exactly
when the graph point lies in the original open subspace. The affine
open and its coordinate ring are fixed for the entire pivot chart. -/
theorem ResolvedCompactification.affine_coordinates {D : InitialCompactification p h}
    (R : ResolvedCompactification D) (k : R.L.Index)
    (hne : (patchImage k (projectiveClosure R.L.coordinates)).Nonempty) :
    let H := ResolutionCharts.chartIdeal ℂ (sphereFamily R.L) k
    ∃ ι : Spec (CommRingCat.of (MvPolynomial R.L.Index ℂ ⧸ H)) ⟶ R.Z,
      IsOpenImmersion ι ∧
      ι ≫ R.π = Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial R.L.Index ℂ ⧸ H))) ∧
      ∀ (y : R.L.Space), y.val k k ≠ 0 →
        ∃ hx : R.L.pivotVec k y ∈ MvPolynomial.zeroLocus ℂ H,
          let u := ResolutionCharts.pointOfZero H (R.L.pivotVec k y) hx
          u ≫ ι ≫ R.π = 𝟙 _ ∧
            ∀ t : PrimeSpectrum ℂ, ι (u t) ∈ Set.range R.j ↔ y ∈ Set.range R.L.includeX := by
  intro H
  obtain ⟨ι,hι,hbase,hpoint⟩ := (R.affine k hne).points
  refine ⟨ι,hι,hbase,fun y hy => ?_⟩
  have hx : R.L.pivotVec k y ∈ MvPolynomial.zeroLocus ℂ H := by
    rw [← R.equations k]
    exact ⟨_,y.property,hy,rfl⟩
  obtain ⟨hu,hboundary⟩ := hpoint _ hx
  refine ⟨hx,hu,fun t => ?_⟩
  have hb := hboundary t
  rw [MvPolynomial.eval_X] at hb
  have hu' := hb.trans (R.L.affine_pivot_criterion y k hy).symm
  change ι _ ∉ (R.E.support : Set R.Z) ↔ _ at hu'
  rwa [R.support, Set.mem_compl_iff, not_not] at hu'

theorem ResolvedCompactification.logModel {D : InitialCompactification p h}
    (R : ResolvedCompactification D) : LogModel p h :=
  ⟨D,R.L,R.m,R.charts,R.holomorphic⟩

theorem resolvedCompactification_of_center
    (resolve : ∀ {Y : Scheme.{0}} [IsIntegral Y] (π : Y ⟶ Spec (CommRingCat.of ℂ))
      [IsProper π] (V : Y.Opens), (V : Set Y).Nonempty → V ≤ π.smoothLocus →
        ∃ J : Y.IdealSheafData, (∀ y ∈ V, y ∉ J.support) ∧
          ∃ (E : J.blowUp.IdealSheafData) (m : ℕ),
            (∀ z : J.blowUp, z ∈ E.support ↔ J.blowUpπ z ∉ V) ∧
            E.IsSncBoundary ∧ SmoothOfRelativeDimension m (J.blowUpπ ≫ π))
    (D : InitialCompactification p h) : Nonempty (ResolvedCompactification D) := by
  have := Algebraic.invariantSmooth p h
  have := invariant_domain p h
  have : Algebra.FiniteType ℂ (invariantRing p h) := Algebra.FiniteType.of_finitePresentation
  obtain ⟨Z,π,j,E,n,m,g,hp,hs,hj,hd,hπ,he,hc,hg,hcharts⟩ :=
    ResolutionCharts.affine_model_and_charts_of_resolution resolve
      (unitCoordinates D) none rfl (unitCoordinates_gen D)
  let L := ofSections D g hg
  have heq := patchImage_resolution L hg
  have patches := polynomialPatches_of_resolution L hg m
    (fun i l x hx => (hcharts i l x hx).2)
  let A := fun b => (patches b).some
  let I := fun b => ((A b).exists_inverse).some
  refine ⟨⟨Z,π,j,E,m,L,hp,hs,hj,hd,hπ,he,hc,heq,?_,patches,
    L.buildBoundary A I,L.buildBoundary_holomorphic A I⟩⟩
  intro k hk
  obtain ⟨x,hx⟩ := hk
  rw [heq k] at hx
  exact (hcharts k.1 k.2 x hx).1

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
