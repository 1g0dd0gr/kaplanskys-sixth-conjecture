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

public import LeanK6.Rigidity.BoundaryForms.Block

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

local notation "Q" => LinearMap.range (quotientMap C T m i)
local notation "j" => uncutMap (quotientMap C T m i)
local notation "Ω" => stack r hm


namespace Block

variable {D hm hi} (A : Block D hm hi) (c : Arrival C T p m i)

theorem injective (x : (rootAtlas m r).Orb) : Function.Injective ((A.inclusion c).app x) :=
  uncutMap_injective (quotientMap C T m i)

theorem injective_periods : Function.Injective (A.inclusion c).pushZ := by
  intro u v h
  exact Subtype.ext (funext fun x => funext fun y => funext fun a =>
    A.injective c x (congrArg (fun z => z.val x y a) h))

theorem unique_periods (z : A.coefficients.Z)
    (h : arrivalPeriods D sem hm hi c = (A.inclusion c).pushZ z) : z = A.integral :=
  A.injective_periods c (h.symm.trans (A.pull_periods sem c))

include sem in
theorem unique_field (z : ∀ x : Labelled m r,
    Tangent.RealMap (Ω).K.E (A.coefficients.fiber (rootPoint x.proj)))
    (h : ∀ x v, arrivalField D hm hi c x v = (A.inclusion c).app _ (z x v)) :
    z = A.value := by
  funext x
  exact LinearMap.ext fun v => A.injective c _ ((h x v).symm.trans (A.pull_field sem c x v))

include sem in
theorem zero_iff : arrivalClass D hm hi c = 0 ↔ A.cl = 0 := by
  constructor
  · intro h
    have hz := (arrival_periods_zero D sem hm hi c).mpr h
    have v : A.integral = 0 := A.injective_periods c
      (((A.pull_periods sem c).symm.trans hz).trans (map_zero _).symm)
    rw [← A.represents,v,map_zero]
  · intro h
    rw [A.pulls,show blockClass hm hi A.ρ A.a = 0 from h,map_zero]

include sem in
theorem unique_class (b : A.coefficients.H)
    (h : arrivalClass D hm hi c = (A.inclusion c).pushH b) : b = A.cl := by
  have q := A.unique_periods sem c ((rootCanonical hm).lift A.coefficients A.semisimple b) (by
    rw [← (rootCanonical hm).natural,← h]
    rfl)
  exact ((rootCanonical hm).represents _ _ b).symm.trans
    ((congrArg A.coefficients.classOf q).trans A.represents)

variable [IsSemisimpleRing J]
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ t, (C t).act T.curl = 1)

local notation "π" => LinearMap.dualMap (Disks.block_section C T m i)

include A hs hC in
theorem retract_flat (g : Twisted m r) (v : Dual ℂ (invSpace ((multiAction C T m).src i))) :
    π ((restriction D c hi).T g v) = A.ρ g (π v) := by
  apply uncutMap_injective (quotientMap C T m i)
  rw [A.intertwines c]
  exact Disks.dual_flat D c hi hs hC g v

def retraction : (arrival D hm hi c).Flat A.coefficients :=
  letI := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  flat hm _ _ π (A.retract_flat c hs hC)

theorem left (x : (rootAtlas m r).Orb) (v : A.coefficients.fiber x) :
    (A.retraction c hs hC).app x ((A.inclusion c).app x v) = v := by
  apply LinearMap.ext
  intro z
  let w : Dual ℂ Q := v
  exact congrArg w (Disks.block_right C T m i z)

theorem recover_class :
    (A.retraction c hs hC).pushH (arrivalClass D hm hi c) = A.cl := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  rw [A.pulls]
  exact split_class hm _ _ _ _ π (A.retract_flat c hs hC)
    (fun x => LinearMap.ext (fun z => congrArg x (Disks.block_right C T m i z))) A.cl

theorem recover_periods :
    (A.retraction c hs hC).pushZ (arrivalPeriods D sem hm hi c) = A.integral := by
  rw [A.pull_periods sem c]
  exact Subtype.ext (funext fun x => funext fun y => funext fun b =>
    A.left c hs hC x (A.integral.val x y b))

end Block


end LeanK6.Divisibility.RootForms
end
