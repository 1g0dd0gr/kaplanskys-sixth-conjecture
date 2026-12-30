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

public import LeanK6.Moduli.RootStacks.Atlases.Realization
public import LeanK6.Moduli.RootStacks.Atlases.Pull
public import LeanK6.Rigidity.BoundaryForms.PullForm

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.RootSpace
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
open LeanK6.PeriodMaps.Spheres LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Moduli.RootCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5400
variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)]

open RootForms
local notation "hm" => (Fact.out : 2 ≤ m)
local notation "Ω" => (stack r (Fact.out : 2 ≤ m))
open BoundaryRigidity
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
open Presentations GeneralForms
variable {n : ℕ} [Fact (2 ≤ n)]
local notation "hn" => (Fact.out : 2 ≤ n)
variable {f : Twisted m r →* Twisted n r}
    (F : Slice (Fact.out : 2 ≤ m) (Fact.out : 2 ≤ n) f)

def liftData : (roots hm).StackLift (roots hn) F.base :=
  ⟨F.chart,F.hol,ChartIso.ofEq F.square⟩

abbrev onCurve := onCurves F.base

theorem slice_admissible : (canonical m r).Admissible (canonical n r) (onCurve F) :=
  curve_admissible (liftData F)

def comparison (x : Room m r) :
    (onCurve F).obj (point x.base) ⟶ point (fromStable (F.lift x.label).proj) :=
  (toCurves (m:=n) (r:=r)).map (X:=F.base.obj (fromCurves.obj (point x.base)))
    (Y:=rootPoint (F.lift x.label).proj) (F.base.map (atLabel x) ≫ F.compare x.label)

theorem comparison_vertical (x : Room m r) : Vertical (comparison F x) := by
  have t := (charted (liftData F)) (atLabel_vertical x)
  have h : Vertical (F.compare x.label) := by
    rw [F.compare_eq]
    exact ⟨eqToHom (congrArg (rootAtlas n r).point (F.agrees x.label)),
      (show ∀ u v : (rootAtlas n r).Orb, ∀ e : u = v, eqToHom e =
        (rootAtlas n r).jump (eqToHom (congrArg (rootAtlas n r).point e)) by
          rintro _ _ rfl; exact ((rootAtlas n r).jump_id _).symm) _ _ _⟩
  exact to_vertical (vertical_comp t h)

def target (x : Room m r) : Room n r := Room.home (F.lift x.label)

def toTarget (x : Room m r) : (onCurve F).obj (point x.base) ⟶ point (target F x).base :=
  comparison F x ≫ shift (target F x)

theorem toTarget_vertical (x : Room m r) : Vertical (toTarget F x) :=
  vertical_comp (comparison_vertical F x) (shift_jump (target F x))

def tangent (x : Room m r) : Directions m r →L[ℝ] Directions n r :=
  (identify (target F x)).toContinuousLinearMap.comp
    ((F.direction x.label).comp (identify x).symm.toContinuousLinearMap)

variable (L : LocalSystem (atlas n r).Orb) (ss : L.Semisimple) (a : L.H)

def pullAt (w : OneForm L) (x : Room m r) :
    Tangent.RealMap (Directions m r) (L.fiber ((onCurve F).obj (point x.base))) :=
  post (L.T (toTarget F x)) ((w (target F x).base).comp (tangent F x).toLinearMap)

def pull (w : OneForm L) : OneForm (L.pull (onCurve F)) :=
  fun b => pullAt F L w (frame b)

theorem pull_apply (w : OneForm L) (x : Room m r) (v : Directions m r) :
    pullAt F L w x (identify x v) = L.T (toTarget F x)
      (w (target F x).base (identify (target F x) (F.direction x.label v))) := by
  change L.T (toTarget F x) (w _ (identify _ (F.direction _ ((identify x).symm (identify x v))))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

include ss in
theorem pull_at (x : Room m r) (v : Directions m r) :
    pullAt F L (intrinsic L a) x (identify x v) =
      (L.pull toCurves).T (F.base.map (atLabel x)) (atLift hm ((L.pull toCurves).pull F.base)
        ((L.pull toCurves).pullH F.base (L.pullH toCurves a)) x.label v) := by
  rw [pull_apply,intrinsic_apply L ss,form_apply,toTarget,L.comp]
  erw [L.T_parallel]
  change (L.pull toCurves).T (F.base.map (atLabel x) ≫ F.compare x.label)
    (atLift hn (L.pull toCurves) (L.pullH toCurves a) (F.lift x.label)
      (F.direction x.label v)) = _
  rw [LocalSystem.comp,compare_forms F _ (to_admissible.semisimple L ss),
    LocalSystem.T_parallel]

include ss in
theorem pull_intrinsic (x : Room m r) (v : Directions m r) :
    pullAt F L (intrinsic L a) x v =
      intrinsic (L.pull (onCurve F)) (L.pullH (onCurve F) a) x.base v := by
  obtain ⟨v,rfl⟩ := (identify x).surjective v
  obtain ⟨b,rfl⟩ := L.class_surjective a
  rw [pull_at F L ss]
  exact (at_label _ (F.admissible.semisimple _ (to_admissible.semisimple L ss))
    ((L.pull toCurves).pullH F.base (L.pullH toCurves (L.classOf b))) x v).symm

include ss in
theorem pull_eq :
    pull F L (intrinsic L a) = intrinsic (L.pull (onCurve F)) (L.pullH (onCurve F) a) :=
  funext fun b => LinearMap.ext fun v => pull_intrinsic F L ss a (frame b) v

end LeanK6.Divisibility.RootSpace
end

