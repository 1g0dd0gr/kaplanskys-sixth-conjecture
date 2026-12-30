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

public import LeanK6.Rigidity.BoundaryForms.Ordered
public import LeanK6.Rigidity.BoundaryForms.Zero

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

variable (F : Central hm hi r)


def specialize : ((orderedSystem D hm hi c).pull F.base).Flat (arrival D hm hi c) :=
  letI := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  F.identify (orderedRep D c) (restriction D c hi).T (restriction D c hi).fiber
    (identify_fiber D hi c)

theorem specialize_bijective (x : (rootAtlas m r).Orb) :
    Function.Bijective ((specialize D hm hi c F).app x) := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  exact F.bijective _ _ _ (identify_fiber D hi c) c.fiber.dualMap.bijective x

theorem specialize_class :
    (specialize D hm hi c F).pushH ((orderedSystem D hm hi c).pullH F.base
      (orderedClass D hm hi c)) = arrivalClass D hm hi c := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  exact (F.identify_class _ _ _ (identify_fiber D hi c) (orderedH D c)).trans
    (congrArg (descend hm (restriction D c hi).T) (identify_cochain D hi c).symm)

theorem specialize_periods :
    arrivalPeriods D sem hm hi c =
    (specialize D hm hi c F).pushZ ((orderedSystem D hm hi c).pullZ F.base
      (orderedPeriods D sem hm hi c)) := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  exact F.identify_periods _ _ _ (identify_fiber D hi c) (ordered_semisimple D sem c)
    (restriction_semisimple D (spheres r) sem hm c hi) _ _ (identify_cochain D hi c)

theorem specialize_arrow {x y : (rootAtlas m r).Orb} (b : x ⟶ y) :
    (arrivalPeriods D sem hm hi c).val _ _ b =
      (specialize D hm hi c F).app x ((orderedPeriods D sem hm hi c).val _ _ (F.base.map b)) :=
  congrArg (fun z => z.val x y b) (specialize_periods D sem hm hi c F)

include sem in
theorem specialize_tangent (x : Labelled m r) (v : (Ω).K.E) :
    arrivalField D hm hi c x v =
      (specialize D hm hi c F).app _ (atLift hm ((orderedSystem D hm hi c).pull F.base)
        ((orderedSystem D hm hi c).pullH F.base (orderedClass D hm hi c)) x v) := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  exact F.identify_field _ _ _ (identify_fiber D hi c) (ordered_semisimple D sem c)
    (restriction_semisimple D (spheres r) sem hm c hi) _ _ (identify_cochain D hi c) x v

include sem in
theorem specialize_direction (x : Labelled m r) (v : (Ω).K.E) :
    letI := fiber_finite (C:=C) (T:=T) (p:=p) m hi
    read hm (restriction D c hi).T x (arrivalField D hm hi c x v) =
      (restriction D c hi).fiber (read (arity hm hi) (orderedRep D c) (F.lift x)
        (orderedField D hm hi c (F.lift x) (F.direction x v))) := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  exact F.identify_direction _ _ _ (identify_fiber D hi c) (ordered_semisimple D sem c)
    (restriction_semisimple D (spheres r) sem hm c hi) _ _ (identify_cochain D hi c) x v

theorem specialize_read (x : Labelled m r)
    (v : (orderedSystem D hm hi c).fiber (F.base.obj (rootPoint x.proj))) :
    letI := fiber_finite (C:=C) (T:=T) (p:=p) m hi
    read hm (restriction D c hi).T x ((specialize D hm hi c F).app _ v) =
      (restriction D c hi).fiber (read (arity hm hi) (orderedRep D c) (F.lift x)
        ((orderedSystem D hm hi c).parallel (F.compare x) v)) := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  exact F.read_identify _ _ _ (identify_fiber D hi c) x v

include sem in
theorem specialize_zero :
    (orderedSystem D hm hi c).pullH F.base (orderedClass D hm hi c) = 0 ↔
    arrivalClass D hm hi c = 0 := by
  constructor
  · intro h
    rw [← specialize_class D hm hi c F,h,map_zero]
  · intro h
    let E := orderedSystem D hm hi c
    have ss : E.Semisimple := semisimple _ _ (ordered_semisimple D sem c)
    apply (vanishes_iff hm (E.pull F.base) (F.admissible.semisimple E ss) _).mp
    intro x y b
    rw [F.admissible.pull E ss]
    apply (specialize_bijective D hm hi c F x).injective
    exact (specialize_arrow D sem hm hi c F b).symm.trans
      ((congrArg (fun z => z.val x y b) ((arrival_periods_zero D sem hm hi c).mpr h)).trans
        (map_zero _).symm)


end LeanK6.Divisibility.RootForms
end
