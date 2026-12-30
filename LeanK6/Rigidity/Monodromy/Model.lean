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
public import LeanK6.Rigidity.Cohomology.SchemeReductions

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.MonodromyArithmetic
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere
open Geo Geo.SphericalChart ColoredDisk ColoredDisk.FramedLifts LocalSystems.Arithmetic.Curve
open CategoryTheory LeanK6.ProjectiveChart Topology Algebraic SNC LocalSystems.Edge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7700
set_option synthInstance.maxSize 8300
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField
open Constituent Atlas Derived LocalSystems.Common

theorem arithmetic_on_points
    {J : Type} [Ring J] [HopfAlgebra ℂ J] {m : ℕ} {c : Fin m → ℕ}
    [∀ i, NeZero (c i)] (e : J ≃ₐ[ℂ] SplitAlg ℂ c) (T : Crossing ℂ J)
    (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
    (p : List (Fin m)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    {D : InitialCompactification p h} {R : ResolvedCompactification D}
    (C : SchemeCoordinates R)
    (proof : ∀ (b : Piece e T hs p h y) (B : PieceCharts e T hs p h y b),
      Changes.algebra B (sphereBase p h y) = b.act →
      Constituent.Extension.Irreducible b.act → (Set.range (Adjoint.detChar b.act)).Finite →
      adjointFirstZero (V := ↥b.W) B R.L.includeX → ProjectiveForm b.act) :
    C.PointArithmetic e T hs p h y := by
  apply (point_arithmetic_iff e T hs p h y C).mpr
  intro _ _ _ _ _ b B rep
  let q := (sphereInvariantHomeo p h).symm
  have eq : q (characterBase p h y) = sphereBase p h y :=
    (sphereInvariantHomeo p h).symm_apply_apply _
  refine criterion_of_reparam (V := ↥b.W) R.charts B q eq ?_
  rw [rep]
  exact proof b B rep

end LeanK6.Divisibility.MonodromyArithmetic
end
