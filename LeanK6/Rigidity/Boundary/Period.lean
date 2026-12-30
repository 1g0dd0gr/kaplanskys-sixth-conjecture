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

public import LeanK6.Rigidity.BoundaryForms.FourPoint

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6200

namespace LeanK6.Divisibility.BoundaryRigidity
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon Atlas
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.TraceBounds.AntipodeTrace
open DiskBraids DiskBraids.Cable Harmonic Unpack
open LeanK6.Statements.Boundary
open scoped unitInterval TensorProduct

section Paper
open LeanK6.PeriodMaps.Sphere LeanK6.PeriodMaps.Sphere.Geo
open SphericalChart Latitude LeanK6.GroundField LeanK6.PeriodMaps.Spheres
variable {J : Type} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)] (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))

/-- §§4.2–4.4. Assume only the conclusion of the §3 argument. The
interval and pentagon identities for the period come from Lemma 4.3. -/
theorem four_point_of_cycles (covered : CoveredCycles e T hs) :
    FourPointVanishing e T hs :=
  LeanK6.Divisibility.RootForms.four_point_of_cycles e T hs covered

/- Proposition 4.4 on the paper's twisted spheres. The bound comes from
the vanishing of the cokernel in the high multidegrees of Section 3. -/
export LeanK6.Divisibility.RootForms (proposition_4_4_paper)

end Paper
end LeanK6.Divisibility.BoundaryRigidity
end
