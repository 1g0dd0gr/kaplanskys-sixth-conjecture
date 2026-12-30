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

public import LeanK6.Moduli.Relabeling.CurveReading
public import LeanK6.Moduli.Relabeling.Inverse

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

open RootSpace

theorem encode_inertia (X : Gerbe.Reading m r) (u : X.point ⟶ X.point)
    (Y : Room m r) (h : Y.label = X.room.label)
    (b : curve (m:=m) (r:=r) X.point ⟶ Y.base) :
    ((Gerbe.Reading.mk X.point Y b).encode (Gerbe.Reading.mk X.point Y b) u).val =
      (X.encode X u).val := by
  let Z := Gerbe.Reading.mk X.point Y b
  let a := Z.encode Z u
  let g : Room.From X.room X.room :=
    ⟨a.val,by rw [← h];exact a.property⟩
  have e : Room.transfer g = Room.transfer (X.encode X u) := by
    apply RootCurve.Arrow.ext
    intro i
    have t : ((evaluateCurve m r).map u).scale i =
        (weightAt hm (reconstruct Y.label.proj) (turns m r g.val) i).val.val :=
      reading_scale Z u i
    rw [h] at t
    rw [room_scale,room_scale,← reading_scale]
    exact t.symm
  exact congrArg Subtype.val ((Room.decode X.room X.room).injective e)

namespace Charts
variable {n : ℕ} (e : m + 1 = n) (d : Partition n)
local instance bigCode : Fact (2 ≤ big e d) := ⟨big_two e d⟩
local instance smallCode : Fact (2 ≤ small e d) := ⟨small_two e d⟩
local notation "J" => boundaryJoin e d
local notation "F" => relabel (permutation e d) r

variable {x y : Sources e d r}

def original (v : partitionPoint e d x ⟶ partitionPoint e d y) : Gerbe.output J x ⟶ Gerbe.output J y :=
  ((F).lift O).preimage v

theorem map_original (v : partitionPoint e d x ⟶ partitionPoint e d y) :
    ((F).lift O).map (original e d v) = v :=
  ((F).lift O).map_preimage v

theorem encoded_original (v : partitionPoint e d x ⟶ partitionPoint e d y) :
    ((reading e d x).encode (reading e d y) v).val =
      conjDisk r (position e d).braid
        ((Gerbe.glued J x).encode (Gerbe.glued J y) (original e d v)).val := by
  have h := encoded e d (original e d v)
  rw [map_original] at h
  exact h

theorem encoded_gauge (v : partitionPoint e d x ⟶ partitionPoint e d y) :
    turns m r ((reading e d x).encode (reading e d y) v).val =
      ((reindexMap e d r).base.map (Gerbe.ambientArrow J x y (original e d v))).val := by
  rw [encoded_original,← marking_turns]
  rfl

theorem encoded_joint (v : partitionPoint e d x ⟶ partitionPoint e d y) :
    ((reading e d x).encode (reading e d y) v).val =
      conjDisk r (position e d).braid (jointIncl J r (Gerbe.classify J (original e d v))) := by
  rw [encoded_original,Gerbe.normalized_lift]

theorem encoded_inertia (v : partitionPoint e d x ⟶ partitionPoint e d x) (Y : Room m r)
    (h : Y.label = (position e d).braid • (Gerbe.glued J x).room.label)
    (b : curve (m:=m) (r:=r) (partitionPoint e d x) ⟶ Y.base) :
    ((Gerbe.Reading.mk (partitionPoint e d x) Y b).encode
      (Gerbe.Reading.mk (partitionPoint e d x) Y b) v).val =
      conjDisk r (position e d).braid (jointIncl J r (Gerbe.classify J (original e d v))) :=
  (encode_inertia (reading e d x) v Y h b).trans (encoded_joint e d v)

end Charts

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

