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

public import LeanK6.Rigidity.Cohomology.Analytic.Homeo
public import LeanK6.Rigidity.Cohomology.Retarget
public import LeanK6.Rigidity.Cohomology.Scheme

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The compactification and normal crossings on the analytic space of
complex points of the resolved scheme. Finite joint monodromy and
vanishing of the first cohomology of the direct image are equivalent
to the corresponding assertions on the projective graph.
-/

noncomputable section

open CategoryTheory TopologicalSpace Topology Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 6900
set_option maxRecDepth 6000

namespace SNC

variable {X Y Z V : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [AddCommGroup V] [Module ℂ V] {I : Type*} (D : Atlas.Charts X (V ≃ₗ[ℂ] V) I)
  {j : C(X, Y)} {d : ℕ} (A : Boundary j d) (e : Y ≃ₜ Z)

theorem sourcePoint_surjective (j : C(X, Y)) : Function.Surjective (sourcePoint j e) := by
  intro y
  have h : e y.val ∉ Set.range (e.toContinuousMap.comp j) := by
    rintro ⟨x, hx⟩
    exact y.property ⟨x, e.injective hx⟩
  exact ⟨⟨e y.val, h⟩, Subtype.ext (e.symm_apply_apply _)⟩

theorem Boundary.joint_retarget_iff : (A.retarget e).JointFinite D ↔ A.JointFinite D := by
  refine ⟨?_, A.joint_retarget D e⟩
  intro h y
  obtain ⟨z, rfl⟩ := sourcePoint_surjective e j y
  exact h z

def Boundary.align {k : C(X, Y)} (eq : j = k) : Boundary k d := eq ▸ A

theorem Boundary.joint_align {k : C(X, Y)} (eq : j = k) :
    (A.align eq).JointFinite D ↔ A.JointFinite D := by
  subst k
  rfl

end SNC

namespace SphericalChart.SchemeCoordinates

open LeanK6.SphereDescent Algebraic SNC Derived AlgebraicGeometry
open scoped Classical

variable {α : Type*} {p : List α} {h : 3 ≤ p.length} {D : InitialCompactification p h}
  {R : ResolvedCompactification D} (C : SchemeCoordinates R)

def pointBoundary : Boundary R.analyticInclusion R.m :=
  (R.characterBoundary.retarget C.pointHomeo).align C.character_square

include C in
theorem analytic_geometry :
    Algebra.Smooth ℂ (invariantRing p h) ∧ PathConnectedSpace (Character (invariantRing p h)) ∧
    CompactSpace (AnalyticPoints.Point R.π) ∧ IsOpenEmbedding R.analyticInclusion ∧
    DenseRange R.analyticInclusion := by
  obtain ⟨sm, conn, compact, _, dense⟩ := R.character_open
  refine ⟨sm, conn, C.pointHomeo.compactSpace, R.analyticInclusion_open, ?_⟩
  rw [← C.character_square]
  exact C.pointHomeo.surjective.denseRange.comp dense C.pointHomeo.continuous

theorem smooth_affine (R : ResolvedCompactification D) :
    IsIntegral (AnalyticPoints.affine (invariantRing p h)) ∧
      Smooth (AnalyticPoints.base (invariantRing p h)) := by
  have := R.immersion
  have := R.smooth
  have := SmoothOfRelativeDimension.smooth R.m R.π
  have := invariant_domain p h
  constructor
  · infer_instance
  · rw [show AnalyticPoints.base (invariantRing p h) = R.j ≫ R.π from R.base.symm]
    infer_instance

variable {V : Type} [AddCommGroup V] [Module ℂ V] {I : Type*}
  (B : Atlas.Charts (Character (invariantRing p h)) (V ≃ₗ[ℂ] V) I)

theorem point_joint_iff :
    C.pointBoundary.JointFinite B ↔ R.characterBoundary.JointFinite B := by
  unfold pointBoundary
  rw [Boundary.joint_align, Boundary.joint_retarget_iff]

include C in
theorem point_first_iff :
    Subsingleton (First (directImage B R.analyticInclusion)) ↔
      Subsingleton (First (directImage B R.characterMap)) := by
  rw [← C.character_square]
  exact first_retarget B R.characterMap C.pointHomeo

end SphericalChart.SchemeCoordinates
end LeanK6.PeriodMaps.Sphere.Geo
