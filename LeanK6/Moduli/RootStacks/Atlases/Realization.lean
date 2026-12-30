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

public import LeanK6.Moduli.RootStacks.Atlases.Germs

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

section

variable {A : Type} [Groupoid.{0} A]

theorem admissible_identity (a : Representatives A) : a.Admissible a (𝟭 A) where
  semisimple _ ss := ss
  pull E _ c := by
    obtain ⟨b,rfl⟩ := E.class_surjective c
    rfl

end

variable (E : LocalSystem (atlas m r).Orb) (ss : E.Semisimple) (c : E.H)

include ss in
theorem natural {M : LocalSystem (atlas m r).Orb} (tt : M.Semisimple) (P : E.Flat M)
    (b : RootCurve m r) (v : Directions m r) :
    intrinsic M (P.pushH c) b v = P.app (point b) (intrinsic E c b v) := by
  let D := NormalAction.sphereNormal r hm
  let t := (display m r).admissible
  have h := D.natural (P.restrict (labels m r)) (t.semisimple E ss) (t.semisimple M tt)
    (E.pullH (labels m r) c)
  unfold intrinsic
  erw [on_labels M tt _ (frame b),on_labels E ss _ (frame b),P.restrictH]
  have q := DFunLike.congr_fun (congrFun h (spherePoint (frame b).label)) v
  exact (congrArg (M.parallel (shift (frame b))) q).trans
    (P.natural (Groupoid.inv (shift (frame b))) _).symm

section
variable (L : LocalSystem (rootAtlas m r).Orb) (tt : L.Semisimple) (z : L.H)

include tt in
theorem recover_lift (p : Labelled m r) (v : Directions m r) :
    atLift hm ((L.pull fromCurves).pull toCurves)
        ((L.pull fromCurves).pullH toCurves (L.pullH fromCurves z)) p v =
      L.T (atRoot p.proj) (atLift hm L z p v) := by
  obtain ⟨b,rfl⟩ := L.class_surjective z
  have t := along hm L tt (L.classOf b) (to_admissible.comp from_admissible)
    (admissible_identity _) rootComparison.arrows p v
  exact ((L.T_parallel (atRoot p.proj) _).symm.trans (congrArg (L.T (atRoot p.proj)) t.symm))

def atLabel (x : Room m r) : fromCurves.obj (point x.base) ⟶ rootPoint x.label.proj :=
  fromCurves.map (Groupoid.inv (shift x)) ≫ atRoot x.label.proj

theorem atLabel_vertical (x : Room m r) : Presentations.Vertical (atLabel x) := by
  obtain ⟨a,e⟩ := shift_jump x
  apply Presentations.vertical_comp _ (atRoot_vertical x.label.proj)
  exact from_vertical (Presentations.vertical_inv ⟨a,e⟩)

include tt in
theorem at_label (x : Room m r) (v : Directions m r) :
    intrinsic (L.pull fromCurves) (L.pullH fromCurves z) x.base (identify x v) =
      L.T (atLabel x) (atLift hm L z x.label v) := by
  refine (intrinsic_apply _ (from_admissible.semisimple L tt) _ x v).trans ?_
  rw [form_apply,recover_lift L tt z,atLabel,L.comp]
  rfl

include tt in
theorem at_base (x : Room m r) (v : Directions m r) :
    intrinsic (L.pull fromCurves) (L.pullH fromCurves z) x.base (identify x v) =
      L.T (atLabel x) (baseField hm L z x.label.proj (fromLift hm x.label v)) := by
  rw [field_lift hm L tt]
  exact at_label L tt z x v

end

end LeanK6.Divisibility.RootSpace
end

