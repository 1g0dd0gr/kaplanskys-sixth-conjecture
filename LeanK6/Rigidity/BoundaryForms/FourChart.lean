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
public import LeanK6.Rigidity.BoundaryForms.FourSlice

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
  (sem : Semisimple (u.T.comp D.disk))

variable (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i) (c : Arrival C T p 3 i)
local notation "ht" => Nat.le_succ 2
local notation "U" => centralFamily ht hi r

def FourChartZero : Prop :=
  ∀ (d : Complements C T 3 i r) {M : Moduli.Tree 3} {x : Labelled 3 r}
    (P : Patch M x) {N : Moduli.Tree (p.length-1)} (Q : Patch N (((U).slice d).lift x)) (v : M.Data),
    ((U).slice d).chartPull (orderedSystem D ht hi c) (orderedClass D ht hi c) P Q v = 0

include sem

theorem FourChartZero.from_one (d : Complements C T 3 i r)
    (h : ∀ {M : Moduli.Tree 3} {x : Labelled 3 r} (P : Patch M x)
      {N : Moduli.Tree (p.length-1)} (Q : Patch N (((U).slice d).lift x)) (v : M.Data),
      ((U).slice d).chartPull (orderedSystem D ht hi c) (orderedClass D ht hi c) P Q v = 0) :
    FourChartZero D i hi c := by
  intro d' M x P N Q' v
  obtain ⟨γ⟩ := Slots.joined _ d d'
  obtain ⟨Q⟩ := Patch.exists_at (((U).slice d).lift x)
  have tt := semisimple (arity ht hi) _ (ordered_semisimple D sem c)
  rw [(U).analytic_lemma_4_1 _ tt _ P γ Q Q' v,h,map_zero]

theorem FourChartZero.iff_forms :
    FourChartZero D i hi c ↔ FourFormZero D i hi c := by
  have tt := semisimple (arity ht hi) _ (ordered_semisimple D sem c)
  constructor
  · intro h d
    exact ((U).slice d).chart_ext _ tt (orderedClass D ht hi c)
      (R:=fun _ _ => 0) (fun {_ _} P {_} Q v => h d P Q v)
  · intro h d _ _ P _ Q v
    rw [((U).slice d).chart_pullValue _ tt]
    exact h d _ _

theorem FourChartZero.iff_slice :
    FourChartZero D i hi c ↔ FourSliceZero D sem i hi c :=
  (FourChartZero.iff_forms D sem i hi c).trans (FourSliceZero.iff_forms D sem i hi c).symm

theorem FourChartZero.differential (h : FourChartZero D i hi c)
    (F : Central ht hi r) {M : Moduli.Tree 3} {x : Labelled 3 r} (P : Patch M x)
    {N : Moduli.Tree (p.length-1)} (Q : Patch N (F.lift x)) (v : M.Data) :
    Q.differential (arity ht hi) ((stack r (arity ht hi)).form (orderedRep D c) (orderedH D c))
      (fderiv ℝ (F.localSlice P Q) (Chart.origin M) v) = 0 := by
  have ss := ordered_semisimple D sem c
  have a := (FourChartZero.iff_slice D sem i hi c).mp h
  have b := a.direction F x ((P.tangent ht).symm v)
  have e := congrArg (read (arity ht hi) (orderedRep D c) (F.lift x)) b
  rw [map_zero] at e
  rw [Q.in_patch _ (Tangent.regular _ _ ss _)]
  change Tangent.differential _ _ _ ((Q.tangent _).symm (F.chartTangent P Q v)) = _
  rw [F.chartTangent_eq,ContinuousLinearEquiv.symm_apply_apply,← read_field _ _ ss]
  exact e

end LeanK6.Divisibility.RootForms
end

