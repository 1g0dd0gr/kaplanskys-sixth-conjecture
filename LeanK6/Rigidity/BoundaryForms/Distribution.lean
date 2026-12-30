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

public import LeanK6.Rigidity.BoundaryForms.Graded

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

variable [Fact (2 ≤ p.length-1)]

variable (c : Arrival C T p m i) (d : RootSpace.Factors (cut C T m i) m r)
local notation "F" => RootSpace.atFactor (centralFamily hm hi r) d
local notation "L" => orderedSystem D hm hi c
local notation "a" => orderedClass D hm hi c

abbrev GradedForm (C : ι → Label ℂ J) (T : Crossing ℂ J) (m r : ℕ) [NeZero r] [Fact (2 ≤ m)]
    (β : Fin (m+1) → ι → ℕ) :=
  ∀ _ : RootCurve m r, Tangent.RealMap (Directions m r) (Dual ℂ (Coinvariants.Block C T m β))

def DescendsAt (w : GradedForm C T m r β) : Prop :=
  ∀ (b : RootCurve m r) (v : Directions m r),
    uncut D hm hi c d (point b) (pullForm (F) (L) (a) b v) =
      (Coinvariants.q C T h).dualMap (w b v)

theorem unique_at {w z : GradedForm C T m r β} (u : DescendsAt D hm hi h c d w)
    (v : DescendsAt D hm hi h c d z) : w = z := by
  funext b
  refine LinearMap.ext fun x => ?_
  exact LinearMap.dualMap_injective_of_surjective (Coinvariants.q_surjective C T h)
    ((u b x).symm.trans (v b x))

namespace Block
variable {D hm hi} (A : Block D hm hi)

theorem graded_descends (k : A.equation c d A.omegaBar) :
    DescendsAt D hm hi h c d (A.gradedForm h) := by
  intro b v
  refine ((A.equation_iff c d _).mp k b v).trans ?_
  refine LinearMap.ext fun x => ?_
  refine Eq.symm ((A.graded_omega h b v (Coinvariants.q C T h x)).trans ?_)
  exact congrArg (show Dual ℂ (Coinvariants.product C T m i).Hom from A.omegaBar b v)
    ((Coinvariants.assignment C T h).apply_symm_apply (Coinvariants.pHom C T m i x))

def gradedDual : (A.byDegree h).Flat (restrictionOnCurves D hm hi c d) :=
  Chart.compose (Coinvariants.back A.onCurves (A.atDegree h)) (A.dualOnCurves c (F))

theorem gradedDual_eq (x : (RootSpace.atlas m r).Orb) (v : A.onCurves.fiber x) :
    (A.gradedDual h c d).app x (A.atDegree h x v) = (A.dualOnCurves c (F)).app x v :=
  congrArg ((A.dualOnCurves c (F)).app x) ((A.atDegree h x).symm_apply_apply v)

theorem gradedDual_value (x : (RootSpace.atlas m r).Orb) (v : (A.byDegree h).fiber x) :
    uncut D hm hi c d x ((A.gradedDual h c d).app x v) = (Coinvariants.q C T h).dualMap v := by
  obtain ⟨v,rfl⟩ := (A.atDegree h x).surjective v
  rw [A.gradedDual_eq,← A.pDual_eq,A.pDual_value]
  refine LinearMap.ext fun z => ?_
  refine congrArg (show Dual ℂ (LinearMap.range (quotientMap C T m i)) from v) ?_
  exact (Coinvariants.quotient_value C T m i z).trans (Coinvariants.reads_quotient C T h z).symm

variable (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ t, (C t).act T.curl = 1)

def gradedSplit : (restrictionOnCurves D hm hi c d).Flat (A.byDegree h) :=
  Chart.compose (A.projectionOnCurves c (F) hs hC)
    (Coinvariants.send A.onCurves (A.atDegree h))

theorem gradedSplit_left (x : (RootSpace.atlas m r).Orb) (v : (A.byDegree h).fiber x) :
    (A.gradedSplit h c d hs hC).app x ((A.gradedDual h c d).app x v) = v := by
  obtain ⟨v,rfl⟩ := (A.atDegree h x).surjective v
  rw [A.gradedDual_eq]
  exact congrArg (A.atDegree h x) (A.onCurves_split c (F) hs hC x v)

end Block

end LeanK6.Divisibility.RootForms
end
