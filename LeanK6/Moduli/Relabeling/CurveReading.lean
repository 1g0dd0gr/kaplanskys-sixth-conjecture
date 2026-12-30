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

public import LeanK6.Moduli.Relabeling.CurveBoundary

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

namespace Charts
variable {n : ℕ} (e : m + 1 = n) (d : Partition n)
local instance bigRead : Fact (2 ≤ big e d) := ⟨big_two e d⟩
local instance smallRead : Fact (2 ≤ small e d) := ⟨small_two e d⟩
local notation "J" => boundaryJoin e d
local notation "D" => Moduli.Partitions.cut e d

open RootSpace

def reading (x : Sources e d r) : Gerbe.Reading m r where
  point := partitionPoint e d x
  room := Room.home ((position e d).braid • (Gerbe.glued J x).room.label)
  realize := (atPair e d x).inv

variable {x y : Sources e d r}

def renameLabel (a : Room.From (Gerbe.glued J x).room (Gerbe.glued J y).room) :
    Room.From (reading e d x).room (reading e d y).room :=
  ⟨conjDisk r (position e d).braid a.val,(Labelled.move_smul (position e d).braid a.val _).symm.trans (congrArg ((position e d).braid • ·) a.property)⟩

theorem renamed_exchange (u : Gerbe.output J x ⟶ Gerbe.output J y) :
    Room.exchange (renameLabel e d ((Gerbe.glued J x).encode (Gerbe.glued J y) u)) =
      (toCurve e d r).map (Gerbe.ambientArrow J x y u) := by
  let v := renameLabel e d ((Gerbe.glued J x).encode (Gerbe.glued J y) u)
  let G := (reindexMap e d r).base ⋙ (Moduli.Cut.ambient D r).base
  let a : G.obj (Gerbe.chartD J x) ⟶ G.obj (Gerbe.chartD J y) :=
    ⟨turns m r v.val,Room.projects v⟩
  let b := ((reindexMap e d r).base ⋙ (Moduli.Cut.ambient D r).base).map
    (Gerbe.ambientArrow J x y u)
  have eq : a = b := Subtype.ext (marking_turns (position e d).braid _).symm
  exact congrArg (RootCurve.toRoots m r).map eq

theorem renamed_transfer (u : Gerbe.output J x ⟶ Gerbe.output J y) :
    Room.transfer (renameLabel e d ((Gerbe.glued J x).encode (Gerbe.glued J y) u)) =
      (toCurve e d r).map (Gerbe.ambientArrow J x y u) := by
  rw [Room.transfer,renamed_exchange]
  change Groupoid.inv (𝟙 _) ≫ _ ≫ 𝟙 _ = _
  rw [Groupoid.inv_eq_inv,IsIso.inv_id,Category.id_comp,Category.comp_id]

theorem reading_square (u : Gerbe.output J x ⟶ Gerbe.output J y) :
    (reading e d x).encode (reading e d y) (((relabel (permutation e d) r).lift O).map u) =
      renameLabel e d ((Gerbe.glued J x).encode (Gerbe.glued J y) u) := by
  apply ((reading e d x).encode_iff (reading e d y) _ _).mpr
  rw [renamed_transfer]
  change (onPoints e d r).map u ≫ (atPair e d y).inv = (atPair e d x).inv ≫ _
  apply (cancel_epi (atPair e d x).hom).mp
  rw [Iso.hom_inv_id_assoc,← Category.assoc,← arrow_square,Category.assoc,
    Iso.hom_inv_id,Category.comp_id]

theorem encoded (u : Gerbe.output J x ⟶ Gerbe.output J y) :
    ((reading e d x).encode (reading e d y) (((relabel (permutation e d) r).lift O).map u)).val =
      conjDisk r (position e d).braid ((Gerbe.glued J x).encode (Gerbe.glued J y) u).val :=
  congrArg Subtype.val (reading_square e d u)

end Charts

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

