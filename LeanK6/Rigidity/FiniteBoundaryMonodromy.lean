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
public import LeanK6.Rigidity.Cohomology.Analytic.Integrality

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open CategoryTheory AlgebraicGeometry LeanK6.SphereDescent
open LocalSystems.Common LocalSystems.Edge SNC Derived
open scoped Classical

/-- Integrality for finite local monodromy at infinity, expressed in ordinary sheaf cohomology. -/
def FiniteBoundaryIntegrality : Prop :=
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
    Constituent.Extension.Irreducible ρ → (Set.range (Adjoint.detChar ρ)).Finite →
    FiniteAtBoundary j W →
    Subsingleton (CategoryTheory.Sheaf.H.{0} (directImage E j) 1) → ProjectiveForm ρ

/-- With finite local image and at least one boundary atlas, the exact auxiliary
condition in BettiIntegrality is equivalent to ordinary H¹ vanishing. -/
theorem cohomology_criterion_iff {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup V] [Module ℂ V] {I : Type*}
    {j : C(X,Y)} {d : ℕ} (D : Atlas.Charts X (V ≃ₗ[ℂ] V) I)
    (a : Nonempty (Boundary j d)) (fin : FiniteAtBoundary j D) :
    (∀ R : Boundary j d, R.PeriodClasses D) ↔
      Subsingleton (CategoryTheory.Sheaf.H.{0} (directImage D j) 1) := by
  have aux (R : Boundary j d) :=
    R.betti_iff D (R.middle_of_joint D ((R.joint_intrinsic D).mpr fin))
  exact ⟨fun h => (aux a.some).mp (h a.some), fun h R => (aux R).mpr h⟩

theorem integrality_of_finite_boundary_criterion (criterion : FiniteBoundaryIntegrality) : BettiIntegrality := by
  intro A _ _ hint hsm hpath Z π m hproper hemb hz U hu D hd hs hc hdense
    j o V _ _ _ _ I W E ρ _ _ hir hdet hw he hb
  exact criterion A hint hsm hpath Z π m hproper hemb hz U hu D hd hs hc hdense o V I W
    hir hdet hw ((cohomology_criterion_iff E hb.1 he).mp hb.2)

end LeanK6.PeriodMaps.Sphere.Geo
