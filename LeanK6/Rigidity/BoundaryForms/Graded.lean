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

public import LeanK6.Rigidity.BoundaryForms.Descent
public import LeanK6.Rigidity.Coinvariants.Assignments
public import LeanK6.Rigidity.Coinvariants.Comparison
public import LeanK6.Rigidity.BoundaryForms.Alignment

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
variable [Fintype ι] [Fact (2 ≤ m)] [IsSemisimpleRing J]
    {β : Fin (m+1) → ι → ℕ} (h : Coinvariants.contents C T m i = β)

namespace Block

variable {D hm hi} (A : Block D hm hi)

def atDegree (x : (RootSpace.atlas m r).Orb) :
    A.onCurves.fiber x ≃ₗ[ℂ] Dual ℂ (Coinvariants.Block C T m β) :=
  (Coinvariants.realize C T h).dualMap

abbrev byDegree := Coinvariants.change A.onCurves (A.atDegree h)

theorem byDegree_semisimple : (A.byDegree h).Semisimple :=
  Coinvariants.change_semisimple _ _ A.onCurves_semisimple

abbrev gradedClass : (A.byDegree h).H :=
  (Coinvariants.send A.onCurves (A.atDegree h)).pushH A.onCurvesClass

abbrev gradedForm : RootSpace.OneForm (A.byDegree h) :=
  intrinsic (A.byDegree h) (A.gradedClass h)

abbrev gradedIntegral :=
  (RootSpace.canonical m r).lift (A.byDegree h) (A.byDegree_semisimple h) (A.gradedClass h)

theorem graded_harmonic : Invariant (A.byDegree h) (A.gradedForm h) ∧
    Computes (A.byDegree h) (A.gradedIntegral h) (A.gradedForm h) :=
  ⟨invariant _ (A.byDegree_semisimple h) _,computes _ (A.byDegree_semisimple h) _⟩

theorem graded_value (b : RootCurve m r) (v : Directions m r) :
    A.gradedForm h b v = A.atDegree h (point b) (A.onCurvesForm b v) :=
  RootSpace.natural _ A.onCurves_semisimple _ (A.byDegree_semisimple h)
    (Coinvariants.send A.onCurves (A.atDegree h)) b v

theorem graded_omega (b : RootCurve m r) (v : Directions m r) (z : Coinvariants.Block C T m β) :
    (show Dual ℂ (Coinvariants.Block C T m β) from A.gradedForm h b v) z =
    (show Dual ℂ (Coinvariants.product C T m i).Hom from A.omegaBar b v)
      (Coinvariants.assignment C T h z) := by
  erw [A.graded_value h,A.bar_value]
  rfl

variable {k : (pieces C T m).index} {hk : hits C T m (tally p) k}
    (g : Coinvariants.contents C T m k = β) (B : Block D hm hk)

theorem aligned (f : (pieces C T m).leaf i ≃ₗ[ℂ] (pieces C T m).leaf k)
    (hf : f ∈ (pieces C T m).moves i k) (x : (RootSpace.atlas m r).Orb)
    (v : B.onCurves.fiber x) :
    A.atDegree h x (((alignment f hf A B).restrict RootSpace.fromCurves).app x v) =
      B.atDegree g x v := by
  refine LinearMap.ext fun z =>
    congrArg (show Dual ℂ (LinearMap.range (quotientMap C T m k)) from v) ?_
  change align f hf (Coinvariants.realize C T h z) = Coinvariants.realize C T g z
  exact Subtype.ext ((Coinvariants.value C T h z).trans (Coinvariants.value C T g z).symm)

theorem same_system : A.byDegree h = B.byDegree g := by
  obtain ⟨f,hf⟩ := (Coinvariants.moves_iff C T m i k).mp (h.trans g.symm)
  exact (Coinvariants.same_system _ _ _ _
    ((alignment f hf A B).restrict RootSpace.fromCurves) (A.aligned h g B f hf)).symm

include sem in
theorem same_form : A.gradedForm h = B.gradedForm g := by
  obtain ⟨f,hf⟩ := (Coinvariants.moves_iff C T m i k).mp (h.trans g.symm)
  let P := (alignment f hf A B).restrict RootSpace.fromCurves
  have e : A.onCurvesClass = P.pushH B.onCurvesClass := by
    unfold onCurvesClass
    rw [alignment_class sem f hf A B,LocalSystem.Flat.restrictH]
  funext b
  apply LinearMap.ext
  intro v
  erw [A.graded_value h,B.graded_value g]
  have w : A.onCurvesForm b v = P.app (point b) (B.onCurvesForm b v) := by
    rw [onCurvesForm,e]
    exact RootSpace.natural _ B.onCurves_semisimple _ A.onCurves_semisimple P b v
  rw [w]
  exact A.aligned h g B f hf (point b) (B.onCurvesForm b v)

end Block

end LeanK6.Divisibility.RootForms
end
