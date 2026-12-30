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

public import LeanK6.Rigidity.BoundaryForms.Inverse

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

namespace Block

variable {D hm hi} (A : Block D hm hi) (c : Arrival C T p m i) (F : Central hm hi r)
local notation "Ω" => stack r hm


def dual : A.coefficients.Flat ((orderedSystem D hm hi c).pull F.base) :=
  Chart.compose (A.inclusion c)
    (Chart.inverse (specialize D hm hi c F) (specialize_bijective D hm hi c F))

theorem dual_app (x : (rootAtlas m r).Orb) (v : A.coefficients.fiber x) :
    (specialize D hm hi c F).app x ((A.dual c F).app x v) = (A.inclusion c).app x v :=
  Chart.right (specialize D hm hi c F) (specialize_bijective D hm hi c F) x _

theorem dual_injective (x : (rootAtlas m r).Orb) :
    Function.Injective ((A.dual c F).app x) := by
  intro v w h
  apply A.injective c x
  exact (A.dual_app c F x v).symm.trans
    ((congrArg ((specialize D hm hi c F).app x) h).trans (A.dual_app c F x w))

theorem dual_class :
    (orderedSystem D hm hi c).pullH F.base (orderedClass D hm hi c) =
      (A.dual c F).pushH A.cl := by
  unfold dual
  rw [Chart.composeH]
  refine (Chart.inverseH _ (specialize_bijective D hm hi c F) _).symm.trans ?_
  exact congrArg (Chart.inverse _ (specialize_bijective D hm hi c F)).pushH
    ((specialize_class D hm hi c F).trans (A.pulls c))

theorem dual_periods :
    (orderedSystem D hm hi c).pullZ F.base (orderedPeriods D sem hm hi c) =
      (A.dual c F).pushZ A.integral := by
  let L := orderedSystem D hm hi c
  have ss : L.Semisimple := RootForms.semisimple _ _ (ordered_semisimple D sem c)
  change L.pullZ F.base ((rootCanonical (arity hm hi)).lift L ss (orderedClass D hm hi c)) = _
  rw [← F.admissible.pull]
  exact (congrArg ((rootCanonical hm).lift (L.pull F.base) (F.admissible.semisimple L ss))
    (A.dual_class c F)).trans ((rootCanonical hm).natural (A.dual c F) A.semisimple _ A.cl)

theorem dual_path {x y : (rootAtlas m r).Orb} (b : x ⟶ y) :
    (orderedPeriods D sem hm hi c).val _ _ (F.base.map b) =
      (A.dual c F).app x (A.integral.val _ _ b) :=
  congrArg (fun z => z.val x y b) (A.dual_periods sem c F)

include sem in
theorem dual_field (p : Labelled m r) (v : (Ω).K.E) :
    atLift hm ((orderedSystem D hm hi c).pull F.base)
      ((orderedSystem D hm hi c).pullH F.base (orderedClass D hm hi c)) p v =
    (A.dual c F).app _ (A.value p v) := by
  have ss := RootForms.semisimple (arity hm hi) _ (ordered_semisimple D sem c)
  rw [A.dual_class c F]
  exact atLift_push hm _ A.semisimple (F.admissible.semisimple _ ss) _ p v

include sem in
theorem dual_direction (p : Labelled m r) (v : (Ω).K.E) :
    orderedField D hm hi c (F.lift p) (F.direction p v) =
      (orderedSystem D hm hi c).parallel (F.compare p) ((A.dual c F).app _ (A.value p v)) := by
  have ss := RootForms.semisimple (arity hm hi) _ (ordered_semisimple D sem c)
  exact (F.derivative_compare _ ss (orderedClass D hm hi c) p v).trans
    (congrArg ((orderedSystem D hm hi c).parallel (F.compare p)) (A.dual_field sem c F p v))

theorem unique_cocycle (z : A.coefficients.Z)
    (hz : (orderedSystem D hm hi c).pullZ F.base (orderedPeriods D sem hm hi c) =
      (A.dual c F).pushZ z) : z = A.integral := by
  refine Subtype.ext (funext fun x => funext fun y => funext fun b => A.dual_injective c F x ?_)
  exact congrArg (fun w => w.val x y b) (hz.symm.trans (A.dual_periods sem c F))

include sem in
theorem unique_direction (z : ∀ x : Labelled m r,
    Tangent.RealMap (Ω).K.E (A.coefficients.fiber (rootPoint x.proj)))
    (hz : ∀ p v, orderedField D hm hi c (F.lift p) (F.direction p v) =
      (orderedSystem D hm hi c).parallel (F.compare p) ((A.dual c F).app _ (z p v))) :
    z = A.value := by
  funext p
  exact LinearMap.ext fun v => A.dual_injective c F _
    (((orderedSystem D hm hi c).parallel (F.compare p)).injective
      ((hz p v).symm.trans (A.dual_direction sem c F p v)))

variable [IsSemisimpleRing J]
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ t, (C t).act T.curl = 1)


def projection : ((orderedSystem D hm hi c).pull F.base).Flat A.coefficients :=
  Chart.compose (specialize D hm hi c F) (A.retraction c hs hC)

theorem split_dual (x : (rootAtlas m r).Orb) (v : A.coefficients.fiber x) :
    (A.projection c F hs hC).app x ((A.dual c F).app x v) = v :=
  (congrArg ((A.retraction c hs hC).app x) (A.dual_app c F x v)).trans (A.left c hs hC x v)

end Block


end LeanK6.Divisibility.RootForms
end
