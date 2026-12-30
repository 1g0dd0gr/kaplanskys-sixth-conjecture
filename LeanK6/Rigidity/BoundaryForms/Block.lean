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

public import LeanK6.Rigidity.BoundaryForms.Arrival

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

abbrev blockSystem (ρ : Twisted m r →* End ℂ (Dual ℂ Q)) : LocalSystem (rootAtlas m r).Orb :=
  letI := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  system hm ρ

abbrev blockClass (ρ : Twisted m r →* End ℂ (Dual ℂ Q)) (a : H1 ρ) : (blockSystem hm hi ρ).H :=
  letI := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  descend hm ρ a

def blockInsert (ρ : Twisted m r →* End ℂ (Dual ℂ Q)) (c : Arrival C T p m i)
    (h : ∀ g v, j (ρ g v) = (restriction D c hi).T g (j v)) :
    (blockSystem hm hi ρ).Flat (arrival D hm hi c) :=
  letI := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  flat hm ρ _ j h

structure Block where
  ρ : Twisted m r →* End ℂ (Dual ℂ Q)
  a : H1 ρ
  split : Semisimple ρ
  intertwines : ∀ (c : Arrival C T p m i) g v, j (ρ g v) = (restriction D c hi).T g (j v)
  pulls : ∀ c, arrivalClass D hm hi c =
    (blockInsert D hm hi ρ c (intertwines c)).pushH (blockClass hm hi ρ a)

namespace Block

variable {D hm hi} (A : Block D hm hi)

abbrev coefficients := blockSystem hm hi A.ρ

abbrev cl := blockClass hm hi A.ρ A.a

abbrev inclusion (c : Arrival C T p m i) := blockInsert D hm hi A.ρ c (A.intertwines c)

theorem semisimple : A.coefficients.Semisimple := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  exact RootForms.semisimple hm _ A.split

abbrev integral := (rootCanonical hm).lift A.coefficients A.semisimple A.cl

abbrev value := atLift hm A.coefficients A.cl

theorem represents : A.coefficients.classOf A.integral = A.cl :=
  (rootCanonical hm).represents _ _ _

theorem pull_periods (c : Arrival C T p m i) :
    arrivalPeriods D sem hm hi c = (A.inclusion c).pushZ A.integral := by
  change (rootCanonical hm).lift (arrival D hm hi c) (arrival_semisimple D sem hm hi c)
    (arrivalClass D hm hi c) = _
  rw [A.pulls,(rootCanonical hm).natural]

include sem in
theorem pull_field (c : Arrival C T p m i) (x : Labelled m r) (v : (Ω).K.E) :
    arrivalField D hm hi c x v = (A.inclusion c).app _ (A.value x v) := by
  unfold arrivalField
  rw [A.pulls]
  exact atLift_push hm _ A.semisimple (arrival_semisimple D sem hm hi c) _ x v

include sem in
theorem pull_differential (c : Arrival C T p m i) (x : Labelled m r) (v : (Ω).K.E) :
    letI := fiber_finite (C:=C) (T:=T) (p:=p) m hi
    Tangent.differential Ω (restrictedForm D (spheres r) hm c hi) x v =
      j (Tangent.differential Ω ((Ω).form A.ρ A.a) x v) := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  exact differential_map hm _ _ j (A.intertwines c) A.split
    (restriction_semisimple D (spheres r) sem hm c hi) _ _ (A.pulls c) x v

include sem in
theorem pull_cover (c : Arrival C T p m i) (x y : Labelled m r) :
    restrictedForm D (spheres r) hm c hi x y = j ((Ω).form A.ρ A.a x y) := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  exact (period_equivalence hm _ _ j (A.intertwines c) A.split
    (restriction_semisimple D (spheres r) sem hm c hi) A.a
    (cls (restriction D c hi).period)).mp (A.pull_periods sem c) x y

end Block


end LeanK6.Divisibility.RootForms
end
