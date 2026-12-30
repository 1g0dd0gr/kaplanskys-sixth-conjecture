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

public import LeanK6.Rigidity.BoundaryForms.Endpoint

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
open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable Moduli BoundaryRigidity
open scoped unitInterval TensorProduct
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk)) {m : ℕ} (hm : 2 ≤ m)
  {i : (pieces C T m).index} (hi : hits C T m (tally p) i)
variable (c : Arrival C T p m i)

local notation "Ω" => stack r hm
local notation "V" => Dual ℂ (invSpace (Label.act (wordOf C p)))

variable {k : (pieces C T m).index} (hk : hits C T m (tally p) k) (c' : Arrival C T p m k)
    (f : (pieces C T m).leaf i ≃ₗ[ℂ] (pieces C T m).leaf k)
    (hf : f ∈ (pieces C T m).moves i k)
local notation "M" => dualMove (multiAction C T m) f hf

variable (F : Central hm hi r) (K : Central hm hk r)
local notation "U" => orderedSystem D hm hi c
local notation "U'" => orderedSystem D hm hk c'

def compareSlices : ((U').pull K.base).Flat ((U).pull F.base) :=
  Chart.compose (Chart.compose (specialize D hm hk c' K) (relabel D hm hi c hk c' f hf))
    (Chart.inverse (specialize D hm hi c F) (specialize_bijective D hm hi c F))

local notation "P" => compareSlices D hm hi c hk c' f hf F K

theorem compare_square (x : (rootAtlas m r).Orb) (z : (U').fiber (K.base.obj x)) :
    (specialize D hm hi c F).app x ((P).app x z) =
      (relabel D hm hi c hk c' f hf).app x ((specialize D hm hk c' K).app x z) :=
  Chart.right (specialize D hm hi c F) (specialize_bijective D hm hi c F) x _

theorem compare_bijective (x : (rootAtlas m r).Orb) : Function.Bijective ((P).app x) := by
  have hb : Function.Bijective ((relabel D hm hi c hk c' f hf).app x) :=
    (onInvEquiv _ _ f ((multiAction C T m).moves f hf)).dualMap.bijective
  have hc := (LinearEquiv.ofBijective _ (specialize_bijective D hm hi c F x)).symm.bijective
  exact hc.comp (hb.comp (specialize_bijective D hm hk c' K x))

theorem compare_endpoint :
    ∃ g : colored p, ∀ (x : Labelled m r) (z : (U').fiber (K.base.obj (rootPoint x.proj))),
      read (arity hm hi) (orderedRep D c) (F.lift x)
          ((U).parallel (F.compare x) ((P).app (rootPoint x.proj) z)) =
      u.T (law.push g⁻¹) (read (arity hm hk) (orderedRep D c') (K.lift x)
          ((U').parallel (K.compare x) z)) := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hk
  obtain ⟨g,H,hg⟩ := matching D hi c hk c' f hf
  refine ⟨g,fun x z => ?_⟩
  have inj : Function.Injective (restriction D c hi).fiber := c.fiber.dualMap.injective
  apply inj
  rw [← specialize_read D hm hi c F x,compare_square,← hg,H.parallel,← specialize_read D hm hk c' K x]
  exact read_flat hm _ _ M (matching_flat D hi c hk c' f hf) x _

theorem compare_classes :
    (P).pushH ((U').pullH K.base (orderedClass D hm hk c')) =
      (U).pullH F.base (orderedClass D hm hi c) := by
  unfold compareSlices
  rw [Chart.composeH,Chart.composeH,specialize_class,relabel_class,← specialize_class D hm hi c F]
  exact Chart.inverseH _ _ _

theorem compare_paths {x y : (rootAtlas m r).Orb} (b : x ⟶ y) :
    (orderedPeriods D sem hm hi c).val _ _ (F.base.map b) =
      (P).app x ((orderedPeriods D sem hm hk c').val _ _ (K.base.map b)) := by
  have ss := semisimple (arity hm hi) _ (ordered_semisimple D sem c)
  have tt := semisimple (arity hm hk) _ (ordered_semisimple D sem c')
  have h := (rootCanonical hm).natural P (K.admissible.semisimple _ tt)
    (F.admissible.semisimple _ ss) ((U').pullH K.base (orderedClass D hm hk c'))
  rw [compare_classes,F.admissible.pull U ss,K.admissible.pull U' tt] at h
  exact congrArg (fun z => z.val x y b) h

include sem in
theorem compare_fields (x : Labelled m r) (v : (Ω).K.E) :
    atLift hm ((U).pull F.base) ((U).pullH F.base (orderedClass D hm hi c)) x v =
      (P).app _ (atLift hm ((U').pull K.base) ((U').pullH K.base (orderedClass D hm hk c')) x v) := by
  have ss := semisimple (arity hm hi) _ (ordered_semisimple D sem c)
  have tt := semisimple (arity hm hk) _ (ordered_semisimple D sem c')
  rw [← compare_classes D hm hi c hk c' f hf F K]
  exact atLift_push hm P (K.admissible.semisimple _ tt) (F.admissible.semisimple _ ss) _ x v


end LeanK6.Divisibility.RootForms
end
