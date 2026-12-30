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

public import LeanK6.Rigidity.BoundaryForms.Vanishing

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

variable (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i) (c : Arrival C T p 3 i)
local notation "ht" => Nat.le_succ 2
local notation "U" => centralFamily ht hi r
local notation "L" => orderedSystem D ht hi c
local notation "a" => orderedClass D ht hi c

def OnStratum : Prop :=
  letI : Fact (2 ≤ 3) := ⟨ht⟩
  letI : Fact (2 ≤ p.length-1) := ⟨arity ht hi⟩
  ∀ (d : RootSpace.Factors (cut C T 3 i) 3 r) (b : RootCurve 3 r) (v : RootSpace.Directions 3 r),
    let F := RootSpace.atFactor (U) d
    RootSpace.intrinsic ((L).pull RootSpace.fromCurves) ((L).pullH RootSpace.fromCurves (a))
      ((RootSpace.mapCurves F).obj b) (RootSpace.differential F b v) = 0

def OnSplitting (β : Fin 4 → ι → ℕ) : Prop :=
  (∃ i : (pieces C T 3).index, Coinvariants.contents C T 3 i = β ∧
    hits C T 3 (tally p) i ∧ Nonempty (Arrival C T p 3 i)) ∧
  ∀ (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i),
    Coinvariants.contents C T 3 i = β →
    ∀ c : Arrival C T p 3 i, OnStratum D i hi c

include sem in
theorem stratum_iff : OnStratum D i hi c ↔ FourSliceZero D sem i hi c := by
  exact (FourCurvesZero.iff_values D i hi c).symm.trans ((FourCurvesZero.iff_charts D sem i hi c).trans
    ((FourChartZero.iff_forms D sem i hi c).trans (FourSliceZero.iff_forms D sem i hi c).symm))

variable [Fintype ι] (μ : Integral ℂ J) [Module.Finite ℂ J]
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ t, (C t).act T.curl = 1)
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[ℂ] LeanK6.GroundField.SplitAlg ℂ d)
  (R : Type) [CommRing R] [Algebra ℂ R] [Algebra R (DiskAlg C T)]
  [IsScalarTower ℂ R (DiskAlg C T)]
  (hR : ∀ u₀ : R, algebraMap R (DiskAlg C T) u₀ ∈ invSpace (diskAct C T))

include sem μ hs hC e hR in
theorem proposition_4_4_strata (high : ∀ z : Chains ℂ (DiskAlg C T) 3, concentrated C T (tally p) z →
      tens ℂ (DiskAlg C T) (differential ℂ (DiskAlg C T) 3) z = 0 → Covered ℂ (DiskAlg C T) R z)
    (L₀ : ChamberLift (chambers r)) (β : Fin 4 → ι → ℕ)
    (s : Coinvariants.Splitting (tally p) β) : OnSplitting D β := by
  have t := Coinvariants.hits_choice C T s
  refine ⟨⟨_,Coinvariants.read_choice C T 3 β,t,exists_arrival C T p 3 _ t⟩,?_⟩
  intro k hk g z
  exact (FourCurvesZero.iff_values D k hk z).mp
    (proposition_4_4_contents D sem μ hs hC e R hR high β s k hk g z L₀)

end LeanK6.Divisibility.RootForms
end
