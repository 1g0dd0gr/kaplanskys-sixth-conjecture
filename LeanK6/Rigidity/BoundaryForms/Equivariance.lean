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
  (sem : Semisimple (u.T.comp D.disk))

section
variable (hp : 2 ≤ p.length) (g : colored p)
local notation "A" => u.T.comp D.disk
local notation "E" => system hp (u.T.comp D.disk)
local notation "a" => descend hp A (cls (u.pull D.disk))
local notation "F" => Slice.marking r hp g.val

omit [DecidableEq ι] in
include sem in
theorem endpoint_form (x : Stable p.length r) (v : (stack r hp).K.E) :
    (endpoint D hp g).app (rootPoint x) ((F).pullValue E (baseField hp E a) x v) =
      baseField hp E a x v := by
  have ss := semisimple hp A sem
  rw [(F).pullValue_eq E ss]
  exact (base_push hp _ ((F).admissible.semisimple _ ss)
    ((E).pullH (rootMarking r g.val).induced a) ss (endpoint D hp g) x v).symm.trans
      (congrArg (fun t => baseField hp E t x v) (endpoint_class D hp g))

end

variable {m : ℕ} (hm : 2 ≤ m)
  {i : (pieces C T m).index} (hi : hits C T m (tally p) i)
  (c : Arrival C T p m i)
  {k : (pieces C T m).index} (hk : hits C T m (tally p) k)
  (c' : Arrival C T p m k)
  (f : (pieces C T m).leaf i ≃ₗ[ℂ] (pieces C T m).leaf k)
  (hf : f ∈ (pieces C T m).moves i k)

variable (F : Central hm hi r) (K : Central hm hk r)
local notation "Ω" => stack r hm
local notation "U" => orderedSystem D hm hi c
local notation "U'" => orderedSystem D hm hk c'
local notation "P" => compareSlices D hm hi c hk c' f hf F K

include sem in
theorem compare_pull (x : Stable m r) (v : (Ω).K.E) :
    F.pullValue U (baseField (arity hm hi) U (orderedClass D hm hi c)) x v =
      (P).app (rootPoint x)
        (K.pullValue U' (baseField (arity hm hk) U' (orderedClass D hm hk c')) x v) := by
  have ss := semisimple (arity hm hi) _ (ordered_semisimple D sem c)
  have tt := semisimple (arity hm hk) _ (ordered_semisimple D sem c')
  rw [F.pullValue_eq U ss,K.pullValue_eq U' tt,← compare_classes D hm hi c hk c' f hf F K]
  exact base_push hm _ (K.admissible.semisimple _ tt) _ (F.admissible.semisimple _ ss) _ x v

variable {D hm hi hk} (A : Block D hm hi) (B : Block D hm hk)

include sem in
theorem alignment_form (x : Stable m r) (v : (Ω).K.E) :
    A.form x v = (alignment f hf A B).app (rootPoint x) (B.form x v) := by
  unfold Block.form
  rw [alignment_class sem f hf A B]
  exact base_push hm _ B.semisimple _ A.semisimple _ x v

theorem compare_dual (x : (rootAtlas m r).Orb) (v : B.coefficients.fiber x) :
    (A.dual c F).app x ((alignment f hf A B).app x v) =
      (P).app x ((B.dual c' K).app x v) := by
  apply (specialize_bijective D hm hi c F x).injective
  rw [compare_square,A.dual_app,B.dual_app]
  exact alignment_square c c' f hf A B x v

include sem in
theorem compare_universal (x : Stable m r) (v : (Ω).K.E) :
    (P).app (rootPoint x) ((B.dual c' K).app (rootPoint x) (B.form x v)) =
      (A.dual c F).app (rootPoint x) (A.form x v) := by
  rw [alignment_form sem f hf A B]
  exact (compare_dual c c' f hf F K A B _ _).symm

end LeanK6.Divisibility.RootForms
end
