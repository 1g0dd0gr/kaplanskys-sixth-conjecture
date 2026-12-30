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

public import LeanK6.Rigidity.BoundaryForms.ChartDescent
public import LeanK6.Moduli.RootStacks.Atlases.Chart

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

variable [Fact (2 ≤ m)]

namespace Block

variable {D hm hi} (A : Block D hm hi) (c : Arrival C T p m i) (F : Central hm hi r)

abbrev onCurves := A.coefficients.pull RootSpace.fromCurves

abbrev onCurvesClass : A.onCurves.H :=
  A.coefficients.pullH RootSpace.fromCurves A.cl

theorem onCurves_semisimple : A.onCurves.Semisimple :=
  RootSpace.from_admissible.semisimple A.coefficients A.semisimple

abbrev onCurvesForm : RootSpace.OneForm A.onCurves :=
  RootSpace.intrinsic A.onCurves A.onCurvesClass

abbrev periodsOnCurves :=
  (RootSpace.canonical m r).lift A.onCurves A.onCurves_semisimple A.onCurvesClass

theorem onCurves_harmonic :
    RootSpace.Invariant A.onCurves A.onCurvesForm ∧
    RootSpace.Computes A.onCurves A.periodsOnCurves A.onCurvesForm :=
  ⟨RootSpace.invariant _ A.onCurves_semisimple _,RootSpace.computes _ _ _⟩

theorem onCurves_zero : A.onCurvesForm = 0 ↔ A.cl = 0 := by
  refine (RootSpace.intrinsic_zero _ A.onCurves_semisimple _).trans ?_
  refine ⟨fun h => (RootSpace.curve_zero A.coefficients A.semisimple A.cl).mp ?_,
    fun h => (congrArg (A.coefficients.pullH RootSpace.fromCurves) h).trans (map_zero _)⟩
  exact (congrArg ((RootSpace.canonical m r).lift _ A.onCurves_semisimple) h).trans (map_zero _)

variable [Fact (2 ≤ p.length-1)]

abbrev dualOnCurves := RootSpace.injection F (A.dual c F)

def FactorsOnCurves (w : RootSpace.OneForm A.onCurves) : Prop :=
  ∀ (b : RootCurve m r) (v : RootSpace.Directions m r),
    RootSpace.pullForm F (orderedSystem D hm hi c) (orderedClass D hm hi c) b v =
      (A.dualOnCurves c F).app (RootSpace.point b) (w b v)

include sem in
theorem factorsOnCurves_iff (w : RootSpace.OneForm A.onCurves) :
    A.FactorsOnCurves c F w ↔ w = A.onCurvesForm :=
  RootSpace.factorization_iff F (A.dual c F) (orderedClass D hm hi c) A.cl (A.dual_class c F)
    A.semisimple (RootForms.semisimple _ _ (ordered_semisimple D sem c)) (A.dual_injective c F) w

theorem dualOnCurves_injective (b : (RootSpace.atlas m r).Orb) :
    Function.Injective ((A.dualOnCurves c F).app b) :=
  RootSpace.injection_mono F _ (A.dual_injective c F) b

variable [IsSemisimpleRing J]
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ t, (C t).act T.curl = 1)

abbrev projectionOnCurves := RootSpace.retraction F (A.projection c F hs hC)

theorem onCurves_split (b : (RootSpace.atlas m r).Orb) (v : A.onCurves.fiber b) :
    (A.projectionOnCurves c F hs hC).app b ((A.dualOnCurves c F).app b v) = v :=
  RootSpace.injection_split F _ _ (A.split_dual c F hs hC) b v

end Block

variable [Fact (2 ≤ p.length-1)] (μ : Integral ℂ J) [IsSemisimpleRing J]
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ t, (C t).act T.curl = 1)

include sem μ hs hC in
theorem rooted_lemma_4_2 :
    ∃! A : Block D hm hi,
      RootSpace.Invariant A.onCurves A.onCurvesForm ∧
      RootSpace.Computes A.onCurves A.periodsOnCurves A.onCurvesForm ∧
      ∀ (c : Arrival C T p m i) (F : Central hm hi r),
        (∀ b v, (A.projectionOnCurves c F hs hC).app b ((A.dualOnCurves c F).app b v) = v) ∧
        ∀ w : RootSpace.OneForm A.onCurves, A.FactorsOnCurves c F w ↔ w = A.onCurvesForm := by
  obtain ⟨A,_,_⟩ := analytic_lemma_4_2 D sem hm hi μ hs hC
  exact ⟨A,⟨A.onCurves_harmonic.1,A.onCurves_harmonic.2,fun c F =>
    ⟨A.onCurves_split c F hs hC,A.factorsOnCurves_iff sem c F⟩⟩,
    fun B _ => block_unique D sem hm hi B A⟩

end LeanK6.Divisibility.RootForms
end

