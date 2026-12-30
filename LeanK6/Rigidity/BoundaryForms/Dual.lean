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

public import LeanK6.Rigidity.BoundaryForms.Quotient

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
variable [Fact (2 ≤ m)] [Fact (2 ≤ p.length-1)] [IsSemisimpleRing J]
local notation "H₀" => Coinvariants.homUnit (Action.src (multiAction C T m) i)
local notation "H₁" => Coinvariants.homUnit (Label.act (Coinvariants.factors C T m i))
local notation "U" => centralFamily hm hi r

variable (c : Arrival C T p m i) (d : RootSpace.Factors (cut C T m i) m r)
local notation "F" => RootSpace.atFactor (centralFamily hm hi r) d
local notation "L" => orderedSystem D hm hi c
local notation "a" => orderedClass D hm hi c

abbrev restrictionOnCurves :=
  ((orderedSystem D hm hi c).pull RootSpace.fromCurves).pull
    (RootSpace.onCurve (RootSpace.atFactor (centralFamily hm hi r) d))

def uncut (x : (RootSpace.atlas m r).Orb) :
    (restrictionOnCurves D hm hi c d).fiber x ≃ₗ[ℂ] Dual ℂ H₀ :=
  let y := RootSpace.fromCurves.obj x
  let e := (L).parallel ((RootSpace.baseSquare (F)).arrows.app x)
  let z := LinearEquiv.ofBijective ((specialize D hm hi c (F)).app y)
    (specialize_bijective D hm hi c (F) y)
  (e.trans z).trans (Coinvariants.fromUnit _).dualMap

namespace Block

variable {D hm hi} (A : Block D hm hi)

def pDual : A.quotient.Flat (restrictionOnCurves D hm hi c d) :=
  Chart.compose A.backward (A.dualOnCurves c (F))

theorem pDual_eq (x : (RootSpace.atlas m r).Orb) (v : A.onCurves.fiber x) :
    (A.pDual c d).app x (A.atQuotient x v) = (A.dualOnCurves c (F)).app x v :=
  congrArg ((A.dualOnCurves c (F)).app x) ((A.atQuotient x).symm_apply_apply v)

theorem pDual_value (x : (RootSpace.atlas m r).Orb) (v : A.quotient.fiber x) :
    uncut D hm hi c d x ((A.pDual c d).app x v) = (Coinvariants.pHom C T m i).dualMap v := by
  obtain ⟨v,rfl⟩ := (A.atQuotient x).surjective v
  rw [A.pDual_eq]
  let y := RootSpace.fromCurves.obj x
  let e := (RootSpace.baseSquare (F)).arrows.app x
  change (Coinvariants.fromUnit ((multiAction C T m).src i)).dualMap
    ((specialize D hm hi c (F)).app y
      ((L).parallel e ((L).T e ((A.dual c (F)).app y v)))) = _
  rw [LocalSystem.parallel_T,A.dual_app]
  exact (Coinvariants.dual_quotient C T m i v).symm

theorem pDual_injective (x : (RootSpace.atlas m r).Orb) :
    Function.Injective ((A.pDual c d).app x) := by
  intro v w h
  have q := congrArg (uncut D hm hi c d x) h
  rw [A.pDual_value,A.pDual_value] at q
  exact LinearMap.dualMap_injective_of_surjective (Coinvariants.onto_hom C T m i) q

variable (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ t, (C t).act T.curl = 1)

def pSplit : (restrictionOnCurves D hm hi c d).Flat A.quotient :=
  Chart.compose (A.projectionOnCurves c (F) hs hC) A.forward

theorem pSplit_left (x : (RootSpace.atlas m r).Orb) (v : A.quotient.fiber x) :
    (A.pSplit c d hs hC).app x ((A.pDual c d).app x v) = v := by
  obtain ⟨v,rfl⟩ := (A.atQuotient x).surjective v
  rw [A.pDual_eq]
  exact congrArg (A.atQuotient x) (A.onCurves_split c (F) hs hC x v)

end Block

end LeanK6.Divisibility.RootForms
end
