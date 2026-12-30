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

public import LeanK6.Rigidity.ResolutionOfPairs.ProjectiveAtlas
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.SchemeCoordinates

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Gluing the normalized graph charts

The coordinates on two pivot charts differ by division by the new
pivot. The localization comparison identifies their points of the
resolved scheme. In the same way a graph point from the original
quotient maps to the image of the corresponding complex character.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

open LeanK6.ProjectiveChart Algebraic LinearSystem
open AlgebraicGeometry CategoryTheory
open scoped Classical

set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 7600
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {α : Type*} {p : List α} {h : 3 ≤ p.length}
    {D : InitialCompactification p h} {K : Type} [Field K] [Algebra ℂ K]

namespace ResolvedCompactification

variable (R : ResolvedCompactification D)

abbrev Atlas (q : invariantRing p h →ₐ[ℂ] K) :=
  ResolutionCharts.ProjectiveAtlas q (sphereFamily R.L)
    (fun i => MvPolynomial.X (none,i.2)) R.π R.j R.E

theorem coordinate_value (x : SphereSpace p h) (i : R.L.Index) :
    sphereInvariantHomeo p h x (sphereFamily R.L i) = (R.L.coordinates x).val i :=
  congrFun (R.L.read x) i

theorem active {q : invariantRing p h →ₐ[ℂ] K} (hq : Function.Injective q)
    {i : R.L.Index} (hi : R.hasPivot i) :
    q (sphereFamily R.L i) ≠ 0 := by
  obtain ⟨x,hx⟩ := hi
  rw [R.equations i] at hx
  obtain ⟨h₁,h₂⟩ := ResolutionCharts.pivot_ne q hq (unitCoordinates D)
    R.L.sectionFn i.1 i.2 x hx
  rw [sphereFamily, ResolutionCharts.productFamily, map_mul]
  exact mul_ne_zero h₁ h₂

theorem hasPivot_of_active {q : invariantRing p h →ₐ[ℂ] K}
    {i : R.L.Index} (hi : q (sphereFamily R.L i) ≠ 0) :
    R.hasPivot i := by
  have := Algebraic.invariantSmooth p h
  have := invariant_domain p h
  have : Algebra.FiniteType ℂ (invariantRing p h) := Algebra.FiniteType.of_finitePresentation
  by_contra he
  have hzero : sphereFamily R.L i = 0 := by
    apply ResolutionCharts.eq_zero_of_characters (k := ℂ)
    intro u
    obtain ⟨x,rfl⟩ := (sphereInvariantHomeo p h).surjective u
    rw [R.coordinate_value x i]
    by_contra hn
    exact he ⟨_,_,(R.L.includeX x).property,pi_pivot_ne i (R.L.coordinates x) hn,rfl⟩
  exact hi (by rw [hzero, map_zero])

theorem hasPivot_of_ne (y : R.L.Space) (i : R.L.Index)
    (hi : y.val i i ≠ 0) : R.hasPivot i :=
  ⟨_,_,y.property,hi,rfl⟩

theorem point_in_chart (y : R.L.Space) (i : R.L.Index) (hi : y.val i i ≠ 0) :
    R.L.pivotVec i y ∈ MvPolynomial.zeroLocus ℂ (R.pivotIdeal i) := by
  rw [pivotIdeal, ← R.equations i]
  exact ⟨_,y.property,hi,rfl⟩

theorem normalize_twice (y : R.L.Space) (i l : R.L.Index)
    (hi : y.val i i ≠ 0) (hl : y.val l l ≠ 0) :
    R.L.pivotVec i y l ≠ 0 ∧ ∀ r,
      R.L.pivotVec l y r = R.L.pivotVec i y r / R.L.pivotVec i y l := by
  obtain ⟨v,hv⟩ := projectiveClosure_subset R.L.coordinates y.property
  change patchRead i y.val l ≠ 0 ∧
    ∀ r, patchRead l y.val r = patchRead i y.val r / patchRead i y.val l
  rw [← hv] at hi hl ⊢
  have hi' := (pi_pivot_ne_iff i v).mp hi
  have hl' := (pi_pivot_ne_iff l v).mp hl
  rw [patchRead_pi i v hi',patchRead_pi l v hl']
  exact ⟨div_ne_zero hl' hi',fun r => (div_div_div_cancel_right₀ hi' (v.val r) (v.val l)).symm⟩

theorem normalize_at_character (x : SphereSpace p h) (i : R.L.Index)
    (hi : (R.L.includeX x).val i i ≠ 0) :
    sphereInvariantHomeo p h x (sphereFamily R.L i) ≠ 0 ∧
      R.L.pivotVec i (R.L.includeX x) =
        ResolutionCharts.normalized (sphereFamily R.L) i (sphereInvariantHomeo p h x) := by
  have hv := (pi_pivot_ne_iff i (R.L.coordinates x)).mp hi
  refine ⟨(R.coordinate_value x i).trans_ne hv,?_⟩
  change patchRead i (pi (R.L.coordinates x)) = _
  rw [patchRead_pi i _ hv]
  funext r
  rw [ResolutionCharts.normalized,R.coordinate_value x r,R.coordinate_value x i]

theorem coordinates_of_atlas {q : invariantRing p h →ₐ[ℂ] K} (hq : Function.Injective q)
    (C : R.Atlas q) : Nonempty (SchemeCoordinates R) := by
  have : IsProper R.π := R.proper
  have hp (y : R.L.Space) : ∃ i : R.L.Index, y.val i i ≠ 0 :=
    exists_pivot (projectiveClosure_subset R.L.coordinates y.property)
  choose idx hidx using hp
  have hn (y : R.L.Space) : q (sphereFamily R.L (idx y)) ≠ 0 :=
    R.active hq (R.hasPivot_of_ne y _ (hidx y))
  let f : R.L.Space → AnalyticPoints.Point R.π := fun y =>
    ⟨ResolutionCharts.pointOfZero _ _ (R.point_in_chart y _ (hidx y)) ≫ C.ι _ (hn y),
      C.point_base _ (hn y) _ (R.point_in_chart y _ (hidx y))⟩
  refine ⟨⟨f,fun i hi => C.ι i (R.active hq hi),fun i hi => C.immersion i (R.active hq hi),
    fun i hi => C.base i (R.active hq hi),?_,?_,?_,?_⟩⟩
  · intro z
    obtain ⟨i,hi,hz⟩ := C.cover z
    exact ⟨i,R.hasPivot_of_active hi,hz⟩
  · intro i hi y hy hx
    obtain ⟨hn',hrow⟩ := R.normalize_twice y (idx y) i (hidx y) hy
    exact C.overlap (idx y) i (hn y) (R.active hq hi) _ _
      (R.point_in_chart y _ (hidx y)) hx hn' hrow
  · intro y t
    have hb := C.support _ (hn y) _ (R.point_in_chart y _ (hidx y)) t
    rw [MvPolynomial.eval_X] at hb
    have he := hb.trans (R.L.affine_pivot_criterion y _ (hidx y)).symm
    change (f y).val t ∉ (R.E.support : Set R.Z) ↔ _ at he
    rwa [R.support, Set.mem_compl_iff, not_not] at he
  · intro x
    obtain ⟨h₁,h₂⟩ := R.normalize_at_character x _ (hidx (R.L.includeX x))
    exact C.affine hq R.base _ (hn (R.L.includeX x)) (sphereInvariantHomeo p h x)
      h₁ _ (R.point_in_chart _ _ (hidx _)) h₂

end ResolvedCompactification

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
