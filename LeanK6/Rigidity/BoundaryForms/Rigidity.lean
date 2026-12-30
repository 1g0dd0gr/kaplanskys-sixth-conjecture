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

public import LeanK6.Rigidity.BoundaryForms.Marked

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable Moduli BoundaryRigidity
open scoped unitInterval TensorProduct

open LeanK6.PeriodMaps.Sphere LeanK6.PeriodMaps.Sphere.Geo
open SphericalChart Latitude LeanK6.GroundField
variable {J : Type} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)] (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))

theorem marked_iff_rigidity : RootMarkedVanishing e T hs ↔
    ∃ c : ℕ, ∀ p : List (Fin n), (∀ i, c ≤ tally p i) →
      ∀ (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1)
        (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)),
        Subsingleton (Cochain.H1 (Adjoint.dualAction
          (doubleSphereRoot e T hs p h y hr))) := by
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨N,fun p hp r _ hr h y => (Cochain.rigid_iff _).mp ?_⟩
    intro z hz
    exact (marked_zero_iff e T hs r hr p h y z hz 1).mp (hN p hp r hr h y z hz 1)
  · rintro ⟨N,hN⟩
    refine ⟨N,fun p hp r _ hr h y z hz b => ?_⟩
    exact (marked_zero_iff e T hs r hr p h y z hz b).mpr
      ((Cochain.rigid_iff _).mpr (hN p hp r hr h y) z hz)

theorem rigidity_of_marked (zero : RootMarkedVanishing e T hs) :
    ∃ c : ℕ, ∀ p : List (Fin n), (∀ i, c ≤ tally p i) →
      ∀ (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1)
        (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)),
        Subsingleton (Cochain.H1 (Adjoint.dualAction
          (doubleSphereRoot e T hs p h y hr))) :=
  (marked_iff_rigidity e T hs).mp zero

variable [Nonempty (Fin n)]

theorem rigidity_of_root_four_points (zero : RootFourPointVanishing e T hs) :
    ∃ c : ℕ, ∀ p : List (Fin n), (∀ i, c ≤ tally p i) →
      ∀ (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1)
        (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)),
        Subsingleton (Cochain.H1 (Adjoint.dualAction
          (doubleSphereRoot e T hs p h y hr))) :=
  rigidity_of_marked e T hs (marked_of_four_points e T hs zero)

theorem rigidity_of_four_points (zero : FourPointVanishing e T hs) :
    ∃ c : ℕ, ∀ p : List (Fin n), (∀ i, c ≤ tally p i) →
      ∀ (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1)
        (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)),
        Subsingleton (Cochain.H1 (Adjoint.dualAction
          (doubleSphereRoot e T hs p h y hr))) :=
  rigidity_of_root_four_points e T hs (of_cover e T hs zero)

theorem uniform (ht : Function.Surjective (T.doubled hs).drinfeld) :
    ∃ c : ℕ, ∀ p : List (Fin n), (∀ i, c ≤ tally p i) →
      ∀ (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1)
        (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)),
        Subsingleton (Cochain.H1 (Adjoint.dualAction
          (doubleSphereRoot e T hs p h y hr))) :=
  rigidity_of_root_four_points e T hs
    (root_four_point_of_cycles e T hs (_root_.Divisibility.InvariantHomology.disk_high e T hs ht))


end LeanK6.Divisibility.RootForms
end
