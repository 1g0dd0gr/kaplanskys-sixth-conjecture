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

public import LeanK6.Rigidity.Coinvariants.Coefficients
public import LeanK6.Moduli.RootStacks.Atlases.Product

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 670000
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
open Cochain Canonical Moduli Elliptic Topology Filter BoundaryRigidity
open scoped Classical RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable
open scoped unitInterval TensorProduct

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk)) {m : ℕ} (hm : 2 ≤ m)
  {i : (pieces C T m).index} (hi : hits C T m (tally p) i)

open RootSpace
variable [Fact (2 ≤ m)] [IsSemisimpleRing J]
local notation "H₀" => Coinvariants.homUnit (Action.src (multiAction C T m) i)
local notation "H₁" => Coinvariants.homUnit (Label.act (Coinvariants.factors C T m i))
local notation "U" => centralFamily hm hi r
local notation "δ" => RootSpace.Factors (cut C T m i) m r

namespace Block

variable {D hm hi} (A : Block D hm hi)

def atQuotient (x : (RootSpace.atlas m r).Orb) : A.onCurves.fiber x ≃ₗ[ℂ] Dual ℂ H₁ :=
  (Coinvariants.overImage C T m i).dualMap

abbrev quotient := Coinvariants.change A.onCurves A.atQuotient

abbrev forward := Coinvariants.send A.onCurves A.atQuotient

abbrev backward := Coinvariants.back A.onCurves A.atQuotient

theorem quotient_split : A.quotient.Semisimple :=
  Coinvariants.change_semisimple _ _ A.onCurves_semisimple

abbrev quotientClass : A.quotient.H := A.forward.pushH A.onCurvesClass

abbrev omegaBar : RootSpace.OneForm A.quotient := intrinsic A.quotient A.quotientClass

abbrev integralBar := (RootSpace.canonical m r).lift A.quotient A.quotient_split A.quotientClass

theorem harmonic_bar : Invariant A.quotient A.omegaBar ∧
    Computes A.quotient A.integralBar A.omegaBar :=
  ⟨invariant _ A.quotient_split _,computes _ A.quotient_split _⟩

theorem bar_value (b : RootCurve m r) (v : Directions m r) :
    A.omegaBar b v = A.atQuotient (point b) (A.onCurvesForm b v) :=
  RootSpace.natural _ A.onCurves_semisimple _ A.quotient_split A.forward b v

theorem bar_zero : A.omegaBar = 0 ↔ A.cl = 0 := by
  refine (intrinsic_zero _ A.quotient_split _).trans ?_
  refine (Coinvariants.send_zero _ _ _).trans ?_
  exact (intrinsic_zero _ A.onCurves_semisimple _).symm.trans A.onCurves_zero

end Block

end LeanK6.Divisibility.RootForms
end
