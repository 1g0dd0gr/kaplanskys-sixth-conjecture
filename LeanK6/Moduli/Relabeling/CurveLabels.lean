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

public import LeanK6.Moduli.Relabeling.CurveEncoding
public import LeanK6.Moduli.Relabeling.CurveGauge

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
variable (c : Disk m) (X Y : Gerbe.Reading m r)

abbrev marked (r : ℕ) [NeZero r] : Orbifold.Action.Chart (rooted m r) ⥤ RootCurve m r :=
  (rootMarking r c).base ⋙ RootCurve.toRoots m r

def reading : Gerbe.Reading m r where
  point := ((relabel (positions m c) r).lift O).obj X.point
  room := Room.home (c • X.room.label)
  realize := by
    change (viaRoots c r).obj X.point ⟶ (marked c r).obj (ambient X)
    exact (natural c r).inv.app X.point ≫ (marked c r).map (link X)

def renamed (u : X.point ⟶ Y.point) : Room.From (reading c X).room (reading c Y).room :=
  let a := X.encode Y u
  ⟨conjDisk r c a.val,(Labelled.move_smul c a.val _).symm.trans (congrArg (c • ·) a.property)⟩

theorem transfer (u : X.point ⟶ Y.point) :
    Room.transfer (renamed c X Y u) = (marked c r).map (action X Y u) := by
  rw [Room.transfer]
  change Groupoid.inv (𝟙 _) ≫ Room.exchange (renamed c X Y u) ≫ 𝟙 _ = _
  rw [Groupoid.inv_eq_inv,IsIso.inv_id,Category.id_comp,Category.comp_id]
  let v := renamed c X Y u
  let G := (rootMarking r c).base
  let a : G.obj (ambient X) ⟶ G.obj (ambient Y) := ⟨turns m r v.val,Room.projects v⟩
  have eq : a = G.map (action X Y u) := Subtype.ext (marking_turns c _).symm
  exact congrArg (RootCurve.toRoots m r).map eq

theorem reading_square (u : X.point ⟶ Y.point) :
    (reading c X).encode (reading c Y) (((relabel (positions m c) r).lift O).map u) =
      renamed c X Y u := by
  apply ((reading c X).encode_iff (reading c Y) _ _).mpr
  rw [transfer]
  exact Gerbe.intertwine (marked c r) ((chart m r).map u) ((viaRoots c r).map u)
    ((natural c r).inv.app X.point) ((natural c r).inv.app Y.point)
    (link X) (link Y) (action X Y u) ((marked c r).map (action X Y u))
    ((natural c r).inv.naturality u) (link_comp X Y u) rfl

theorem encoded (u : X.point ⟶ Y.point) :
    ((reading c X).encode (reading c Y) (((relabel (positions m c) r).lift O).map u)).val =
      conjDisk r c (X.encode Y u).val :=
  congrArg Subtype.val (reading_square c X Y u)

theorem encoded_inertia (u : X.point ⟶ X.point) (R : Room m r)
    (h : R.label = c • X.room.label)
    (b : curve (m:=m) (r:=r) (reading c X).point ⟶ R.base) :
    ((Gerbe.Reading.mk (reading c X).point R b).encode
      (Gerbe.Reading.mk (reading c X).point R b)
        (((relabel (positions m c) r).lift O).map u)).val =
      conjDisk r c (X.encode X u).val :=
  (encode_inertia (reading c X) _ R h b).trans (encoded c X X u)

end Marking

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

