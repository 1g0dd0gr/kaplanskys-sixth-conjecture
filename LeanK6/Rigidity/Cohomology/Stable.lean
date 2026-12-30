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

public import LeanK6.Rigidity.Cohomology.Piece
public import LeanK6.Rigidity.Cohomology.Sphere.StableAtlas

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6, lines 823–841, for the constituent of the spherical block, the doubled
coefficient and the trace-zero local system, using the stable limits of the ramified
transverse discs.
-/

noncomputable section

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace
open ColoredDisk ColoredDisk.FramedLifts Constituent Atlas LocalSystems.Edge SNC Derived
open scoped Classical

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 165000
set_option synthInstance.maxSize 6200
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (H : Integral ℂ J) (p : List (Fin n)) (h : 3 ≤ p.length)
  (y : Special.SL (Fin p.length)) (b : Piece e T hs p h y)
  {r : ℕ} [NeZero r] (hr : T.curl ^ r = 1)
  {Y : Type} [TopologicalSpace Y] {m : ℕ} {j : C(SphereSpace p h,Y)}
  (A : Boundary j m) (I : Transverse p h A)
  (seen : Seen j (sphereBase p h y) (aroundSet p (framedSpherePush p h y)))
  (ordered : OrderedSemisimple e T p)
  (rigidSphere : Rigid (Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)))
  (rigid : Rigid (Adjoint.dualAction (doubleRoot e T hs hr p)))
  (B : PieceCharts e T hs p h y b) (rep : Changes.algebra B (sphereBase p h y) = b.act)

include H hr I rep seen ordered rigidSphere in
theorem piece_stable_sphere :
    MiddleFirst (V := ↥b.W) A B :=
  piece_marked_sphere e T hs H p h y b hr A seen ordered rigidSphere B rep
    (stable_marked e T hs p h y b hr A I B rep)

include H hr I rep seen ordered rigid in
theorem piece_stable :
    MiddleFirst (V := ↥b.W) A B :=
  piece_stable_sphere e T hs H p h y b hr A I seen ordered
    (doubleSphereRoot_rigid e T hs H p h y hr rigid) B rep

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
