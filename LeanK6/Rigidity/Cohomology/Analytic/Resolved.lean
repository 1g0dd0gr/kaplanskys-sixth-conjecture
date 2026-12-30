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

public import LeanK6.Rigidity.Cohomology.Analytic.Relative
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.ProjectiveResolved

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6. Selection of a single resolved compactification for all irreducible
summands. The geometric and cohomological statement is independent of
the arithmetic implication. The integrality criterion
then gives the invariant projective forms.
-/

noncomputable section

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open CategoryTheory
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace
open ColoredDisk ColoredDisk.FramedLifts Constituent Atlas LocalSystems.Edge SNC Derived
open Algebraic LocalSystems.Common LeanK6.SphereDescent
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


include H hr ordered in
theorem resolved_points
    (rigid : ∀ y, Rigid (Adjoint.dualAction (doubleSphereRoot e T hs p h y hr))) :
    PointModel e T hs p h := by
  obtain ⟨R, proj, ⟨C⟩⟩ := exists_projectiveCoordinates (initialCompactification p h)
  refine ⟨_, R, C, proj, fun y b => ?_⟩
  obtain ⟨B, rep⟩ := piece_system e T hs p h y b
  refine ⟨B, rep, inputs_intrinsic (V := ↥b.W) C.pointBoundary _ _ ?_⟩
  exact point_sphere e T hs H p h y hr ordered (rigid y) C b B rep

theorem scheme_topological (eg : BettiIntegrality) :
    ∃ (D : InitialCompactification p h) (R : ResolvedCompactification D),
      R.Arithmetic e T hs p h y := by
  obtain ⟨R, proj, ⟨C⟩⟩ := exists_projectiveCoordinates (initialCompactification p h)
  exact ⟨_, R, (point_arithmetic_iff e T hs p h y C).mp
    (point_arithmetic_of_integrality e T hs p h y C proj eg)⟩

include H hr ordered rigidSphere in
theorem forms_topological (eg : BettiIntegrality) :
    ∀ b : Piece e T hs p h y, ProjectiveForm b.act := by
  obtain ⟨R, proj, ⟨C⟩⟩ := exists_projectiveCoordinates (initialCompactification p h)
  exact form_of_points e T hs H p h y hr ordered rigidSphere C
    (point_arithmetic_of_integrality e T hs p h y C proj eg)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
