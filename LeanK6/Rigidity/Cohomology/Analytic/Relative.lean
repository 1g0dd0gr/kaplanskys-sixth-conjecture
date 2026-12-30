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

public import LeanK6.Rigidity.Cohomology.Analytic.Application
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.ProjectiveModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6. The point-space application with the two resolution theorems as
explicit inputs. All geometric and cohomological comparisons, including
the projective embedding of the resolved scheme, are used here.
-/

noncomputable section

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open CategoryTheory
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace
open ColoredDisk ColoredDisk.FramedLifts Constituent Atlas LocalSystems.Edge SNC Derived
open AlgebraicGeometry Algebraic LocalSystems.Common LeanK6.SphereDescent
open scoped Classical

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 205000
set_option synthInstance.maxSize 7900
set_option maxRecDepth 7400
set_option linter.unusedSectionVars false

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (H : Integral ℂ J) (p : List (Fin n)) (h : 3 ≤ p.length)
  (y : Special.SL (Fin p.length))
  {r : ℕ} [NeZero r] (hr : T.curl ^ r = 1)
  (ordered : OrderedSemisimple e T p)
  (rigidSphere : Rigid (Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)))


/-- Every irreducible piece has the required Betti rigidity on one
resolved scheme, uniformly in the special-linear base point. -/
def PointModel : Prop :=
  ∃ (D : InitialCompactification p h) (R : ResolvedCompactification D)
    (C : SchemeCoordinates R), ResolutionCharts.HasProjectiveEmbedding R.π ∧
    ∀ (y : Special.SL (Fin p.length)) (b : Piece e T hs p h y),
      ∃ B : PieceCharts e T hs p h y b, Changes.algebra B (sphereBase p h y) = b.act ∧
      let W := B.pullback (sphereInvariantHomeo p h).symm.toContinuousMap
      IntrinsicInputs (V := ↥b.W) C.pointBoundary (characterBase p h y) W

variable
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

include H hr ordered desingularize principalize in
theorem resolved_points_of_resolution
    (rigid : ∀ y, Rigid (Adjoint.dualAction (doubleSphereRoot e T hs p h y hr))) :
    PointModel e T hs p h := by
  obtain ⟨R, proj, ⟨C⟩⟩ := exists_projectiveCoordinates_of_hironaka
    desingularize principalize (initialCompactification p h)
  refine ⟨_, R, C, proj, fun y b => ?_⟩
  obtain ⟨B, rep⟩ := piece_system e T hs p h y b
  refine ⟨B, rep, inputs_intrinsic (V := ↥b.W) C.pointBoundary _ _ ?_⟩
  exact point_sphere e T hs H p h y hr ordered (rigid y) C b B rep

include desingularize principalize in
theorem scheme_topological_of_resolution (eg : BettiIntegrality) :
    ∃ (D : InitialCompactification p h) (R : ResolvedCompactification D),
      R.Arithmetic e T hs p h y := by
  obtain ⟨R, proj, ⟨C⟩⟩ := exists_projectiveCoordinates_of_hironaka
    desingularize principalize (initialCompactification p h)
  exact ⟨_, R, (point_arithmetic_iff e T hs p h y C).mp
    (point_arithmetic_of_integrality e T hs p h y C proj eg)⟩

include H hr ordered rigidSphere desingularize principalize in
theorem forms_topological_of_resolution (eg : BettiIntegrality) :
    ∀ b : Piece e T hs p h y, ProjectiveForm b.act := by
  obtain ⟨R, proj, ⟨C⟩⟩ := exists_projectiveCoordinates_of_hironaka
    desingularize principalize (initialCompactification p h)
  exact form_of_points e T hs H p h y hr ordered rigidSphere C
    (point_arithmetic_of_integrality e T hs p h y C proj eg)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
