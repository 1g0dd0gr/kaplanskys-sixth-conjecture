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

public import LeanK6.Rigidity.BoundaryForms.Flat
public import LeanK6.Rigidity.PeriodForms.Disk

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

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk)) {m : ℕ} (hm : 2 ≤ m)
  {i : (pieces C T m).index} (hi : hits C T m (tally p) i)

variable (c : Arrival C T p m i)

abbrev arrival : LocalSystem (rootAtlas m r).Orb :=
  letI := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  system hm (restriction D c hi).T

abbrev arrivalClass : (arrival D hm hi c).H :=
  letI := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  descend hm (restriction D c hi).T (cls (restriction D c hi).period)

abbrev arrivalPeriods : (arrival D hm hi c).Z :=
  letI := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  periods hm (restriction D c hi).T (restriction_semisimple D (spheres r) sem hm c hi)
    (cls (restriction D c hi).period)

abbrev arrivalField := atLift hm (arrival D hm hi c) (arrivalClass D hm hi c)

include sem in
theorem arrival_semisimple : (arrival D hm hi c).Semisimple := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  exact semisimple hm _ (restriction_semisimple D (spheres r) sem hm c hi)

theorem arrival_class : (arrival D hm hi c).classOf (arrivalPeriods D sem hm hi c) =
    arrivalClass D hm hi c :=
  (rootCanonical hm).represents (arrival D hm hi c) (arrival_semisimple D sem hm hi c)
    (arrivalClass D hm hi c)

theorem arrival_zero : arrivalClass D hm hi c = 0 ↔ cls (restriction D c hi).period = 0 := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  exact descend_zero hm _ _

theorem arrival_periods_zero :
    arrivalPeriods D sem hm hi c = 0 ↔ arrivalClass D hm hi c = 0 := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  exact (periods_zero hm _ (restriction_semisimple D (spheres r) sem hm c hi) _).trans
    (arrival_zero D hm hi c).symm

include sem in
theorem arrival_field_zero :
    (∀ x v, arrivalField D hm hi c x v = 0) ↔ arrivalClass D hm hi c = 0 :=
  atLift_zero_iff hm (arrival D hm hi c) (arrival_semisimple D sem hm hi c) _

include sem in
theorem arrival_differential_zero :
    letI := fiber_finite (C:=C) (T:=T) (p:=p) m hi
    arrivalClass D hm hi c = 0 ↔
      ∀ x v, Tangent.differential (stack r hm) (restrictedForm D (spheres r) hm c hi) x v = 0 := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  exact class_zero_at_lifts hm _ (restriction_semisimple D (spheres r) sem hm c hi) _

theorem read_arrival (x y : Labelled m r) (v : rootPoint x.proj ⟶ rootPoint y.proj) :
    letI := fiber_finite (C:=C) (T:=T) (p:=p) m hi
    read hm (restriction D c hi).T x ((arrivalPeriods D sem hm hi c).val _ _ v) =
      restrictedForm D (spheres r) hm c hi (root_paths hm x y v • y) x := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  exact read_periods hm _ (restriction_semisimple D (spheres r) sem hm c hi) _ x y v

include sem in
theorem read_arrival_field (x : Labelled m r) (v : (stack r hm).K.E) :
    letI := fiber_finite (C:=C) (T:=T) (p:=p) m hi
    read hm (restriction D c hi).T x (arrivalField D hm hi c x v) =
      Tangent.differential (stack r hm) (restrictedForm D (spheres r) hm c hi) x v := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  exact read_field hm _ (restriction_semisimple D (spheres r) sem hm c hi) _ x v


end LeanK6.Divisibility.RootForms
end
