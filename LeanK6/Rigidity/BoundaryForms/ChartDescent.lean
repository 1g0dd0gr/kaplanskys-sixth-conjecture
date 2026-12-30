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

public import LeanK6.Rigidity.BoundaryForms.Geometric
public import LeanK6.Rigidity.BoundaryForms.ChartPull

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

namespace Block

variable {D hm hi} (A : Block D hm hi) (c : Arrival C T p m i) (F : Central hm hi r)

def Factors (w : Form hm A.coefficients) : Prop :=
  ∀ {M : Moduli.Tree m} {x : Labelled m r} (P : Patch M x) {N : Moduli.Tree (p.length-1)}
    (Q : Patch N (F.lift x)) (v : M.Data),
    F.chartPull (orderedSystem D hm hi c) (orderedClass D hm hi c) P Q v =
      (A.dual c F).app (rootPoint x.proj) (w x.proj (fromLift hm x ((P.tangent hm).symm v)))

include sem in
theorem factors_iff (w : Form hm A.coefficients) : A.Factors c F w ↔ w = A.form := by
  have ss := RootForms.semisimple (arity hm hi) _ (ordered_semisimple D sem c)
  constructor
  · intro h
    apply A.unique_pull sem c F w
    exact F.chart_ext _ ss (orderedClass D hm hi c)
      (R:=fun x v => (A.dual c F).app (rootPoint x) (w x v)) (fun {_ _} P {_} Q v => h P Q v)
  · rintro rfl _ _ P _ Q v
    exact (F.chart_pullValue _ ss _ P Q v).trans (A.pull_form sem c F _ _)

include sem in
theorem chart_identity {M : Moduli.Tree m} {x : Labelled m r} (P : Patch M x)
    {N : Moduli.Tree (p.length-1)} (Q : Patch N (F.lift x)) (v : M.Data) :
    inChart (arity hm hi) (orderedSystem D hm hi c) (orderedClass D hm hi c) Q
      (fderiv ℝ (F.localSlice P Q) (Chart.origin M) v) =
    (orderedSystem D hm hi c).parallel (F.compare x) ((A.dual c F).app (rootPoint x.proj)
      (inChart hm A.coefficients A.cl P v)) := by
  have h := (A.factors_iff sem c F A.form).mpr rfl P Q v
  rw [chart_field hm _ A.semisimple,←h,Slice.chartPull,LocalSystem.parallel_T]
  rfl

end Block

variable (μ : Integral ℂ J) [IsSemisimpleRing J]
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ t, (C t).act T.curl = 1)

include sem μ hs hC in
theorem analytic_lemma_4_2 :
    ∃! A : Block D hm hi, Equivariant hm A.coefficients A.form ∧
      Differentiates hm A.coefficients A.integral A.form ∧
      ∀ (c : Arrival C T p m i) (F : Central hm hi r),
        ∀ w : Form hm A.coefficients, A.Factors c F w ↔ w = A.form := by
  obtain ⟨A,⟨he,hd,_⟩,_⟩ := geometric_lemma_4_2 D sem hm hi μ hs hC
  exact ⟨A,⟨he,hd,A.factors_iff sem⟩,fun B _ => block_unique D sem hm hi B A⟩

end LeanK6.Divisibility.RootForms
end

