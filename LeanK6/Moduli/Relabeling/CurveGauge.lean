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

public import LeanK6.Moduli.Relabeling.CurveAmbient

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical

open Moduli SiteCover
open LeanK6.PeriodMaps.Spheres
variable {m r : ℕ}

open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere.Geo Orbifold

open LeanK6.PeriodMaps.Canonical LeanK6.PeriodMaps.Harmonic
open Moduli.Grafted Moduli.Partitions

variable [Fact (2 ≤ m)] [NeZero r]
local notation "O" => complexPoint
local notation "hm" => (Fact.out : 2 ≤ m)

namespace Marking


open RootSpace RootCurve
variable (X Y : Gerbe.Reading m r)

def ambient : Orbifold.Action.Chart (rooted m r) := ⟨X.room.label.proj⟩

def action (u : X.point ⟶ Y.point) : ambient X ⟶ ambient Y :=
  ⟨turns m r (X.encode Y u).val,Room.projects _⟩

theorem exists_link :
    ∃ a : (chart m r).obj X.point ⟶ ambient X,
      lift hm (RootCurve.around ((chart m r).obj X.point).val) X.room.mem a.val a.property =
        ((original m r).hom.app X.point ≫ X.realize ≫ inv X.room.iso) := by
  obtain ⟨g,h,e⟩ := lift_surjective hm (RootCurve.around ((chart m r).obj X.point).val) X.room.mem
    ((original m r).hom.app X.point ≫ X.realize ≫ inv X.room.iso)
  exact ⟨⟨g,h⟩,e⟩

def link : (chart m r).obj X.point ⟶ ambient X := (exists_link X).choose

theorem link_eq :
    lift hm (RootCurve.around ((chart m r).obj X.point).val) X.room.mem (link X).val (link X).property =
      ((original m r).hom.app X.point ≫ X.realize ≫ inv X.room.iso) :=
  (exists_link X).choose_spec

theorem link_comp (u : X.point ⟶ Y.point) :
    (chart m r).map u ≫ link Y = link X ≫ action X Y u := by
  let a := (chart m r).map u
  let t := action X Y u
  let h := RootCurve.around ((chart m r).obj X.point).val
  let k := RootCurve.around ((chart m r).obj Y.point).val
  apply Subtype.ext
  apply RootCurve.lift_unique hm h Y.room.mem (a ≫ link Y).property (link X ≫ t).property
  refine (lift_comp hm h k Y.room.mem a.property (link Y).property (a ≫ link Y).property).symm.trans
    (Eq.trans ?_ (lift_comp hm h X.room.mem Y.room.mem (link X).property t.property
      (link X ≫ t).property))
  rw [link_eq,link_eq]
  change (chart m r ⋙ toRoots m r).map u ≫ (original m r).hom.app Y.point ≫
    Y.realize ≫ inv Y.room.iso =
    ((original m r).hom.app X.point ≫ X.realize ≫ inv X.room.iso) ≫
      Room.exchange (X.encode Y u)
  rw [← Category.assoc,(original m r).hom.naturality u,Category.assoc,← Category.assoc
    ((evaluateCurve m r).map u),X.commutes Y,Room.transfer,Groupoid.inv_eq_inv]
  simp only [Category.assoc,IsIso.hom_inv_id,Category.comp_id]

end Marking

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

