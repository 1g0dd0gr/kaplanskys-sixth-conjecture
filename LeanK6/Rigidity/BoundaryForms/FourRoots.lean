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

public import LeanK6.Rigidity.BoundaryForms.Rooted
public import LeanK6.Rigidity.BoundaryForms.FourChart
public import LeanK6.Moduli.RootStacks.Atlases.Product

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

def FourCurvesZero : Prop :=
  letI : Fact (2 ≤ 3) := ⟨ht⟩
  letI : Fact (2 ≤ p.length-1) := ⟨arity ht hi⟩
  ∀ d : RootSpace.Factors (cut C T 3 i) 3 r, RootSpace.pullForm
    (RootSpace.atFactor (U) d) (L) (a) = 0

include sem

theorem FourCurvesZero.iff_charts :
    FourCurvesZero D i hi c ↔ FourChartZero D i hi c := by
  let : Fact (2 ≤ 3) := ⟨ht⟩
  let : Fact (2 ≤ p.length-1) := ⟨arity ht hi⟩
  have tt := RootForms.semisimple (arity ht hi) _ (ordered_semisimple D sem c)
  constructor
  · intro h d
    have hx := RootSpace.recover_all (U) _ (RootSpace.from_admissible.semisimple _ tt)
      ((L).pullH RootSpace.fromCurves (a)) h d
    intro _ _ P _ Q v
    exact (RootSpace.chart_iff ((U).slice d) (L) tt (a)).mp hx P Q v
  · intro h d
    exact (RootSpace.chart_iff (RootSpace.atFactor (U) d) (L) tt (a)).mpr
      (h (RootSpace.read d))

theorem FourCurvesZero.from_one (d : RootSpace.Factors (cut C T 3 i) 3 r)
    (h : letI : Fact (2 ≤ 3) := ⟨ht⟩
         letI : Fact (2 ≤ p.length-1) := ⟨arity ht hi⟩
         RootSpace.pullForm (RootSpace.atFactor (U) d) (L) (a) = 0) :
    FourCurvesZero D i hi c := by
  let : Fact (2 ≤ 3) := ⟨ht⟩
  let : Fact (2 ≤ p.length-1) := ⟨arity ht hi⟩
  have tt := RootForms.semisimple (arity ht hi) _ (ordered_semisimple D sem c)
  exact RootSpace.at_all (U) _ (RootSpace.from_admissible.semisimple _ tt)
    ((L).pullH RootSpace.fromCurves (a)) d h

omit sem in
theorem FourCurvesZero.iff_values :
    FourCurvesZero D i hi c ↔
      letI : Fact (2 ≤ 3) := ⟨ht⟩
      letI : Fact (2 ≤ p.length-1) := ⟨arity ht hi⟩
      ∀ (d : RootSpace.Factors (cut C T 3 i) 3 r) (b : RootCurve 3 r)
          (v : RootSpace.Directions 3 r),
        let F := RootSpace.atFactor (U) d
        RootSpace.intrinsic ((L).pull RootSpace.fromCurves) ((L).pullH RootSpace.fromCurves (a))
          ((RootSpace.mapCurves F).obj b) (RootSpace.differential F b v) = 0 := by
  let : Fact (2 ≤ 3) := ⟨ht⟩
  let : Fact (2 ≤ p.length-1) := ⟨arity ht hi⟩
  exact ⟨fun h d b v => DFunLike.congr_fun (congrFun (h d) b) v,
    fun h d => funext fun b => LinearMap.ext fun v => h d b v⟩

end LeanK6.Divisibility.RootForms
end

