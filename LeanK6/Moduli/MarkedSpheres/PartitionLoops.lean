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

public import LeanK6.Moduli.MarkedSpheres.Reindex

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps
open LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold
open CategoryTheory
open LeanK6.PeriodMaps.Sphere.Geo
open LeanK6.PeriodMaps.Canonical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}
namespace Partitions
open Grafted
variable {n : ℕ} (e : m+1 = n) (d : Partition n) [NeZero r]

abbrev Sources (r : ℕ) [NeZero r] := Pair (big e d) (small e d) r

def point (x : Sources e d r) : ((cut e d).atlas r).Orb :=
  (reindexMap e d r).induced.obj (nodePoint (boundaryJoin e d) (small_two e d) x)

def pairMap (r : ℕ) [NeZero r] :
    (sphereAtlas (big e d) r).Orb × (sphereAtlas (small e d) r).Orb ⥤ ((cut e d).atlas r).Orb :=
  gerbe (boundaryJoin e d) (big_two e d) (small_two e d) r ⋙ (reindexMap e d r).induced

def reindexLoops (x : Sources e d r) :
    (nodePoint (boundaryJoin e d) (small_two e d) x ⟶
      nodePoint (boundaryJoin e d) (small_two e d) x) ≃* (point e d x ⟶ point e d x) where
  toEquiv := (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (reindexMap e d r).induced).homEquiv
  map_mul' u v := (reindexMap e d r).induced.map_comp u v

def loops (hm : 2 ≤ m) (x : Sources e d r) :
    (point e d x ⟶ point e d x) ≃* (faceNode r e d).Glued :=
  (reindexLoops e d x).symm.trans
    (nodeLoops (boundaryJoin e d) (big_two e d) (small_two e d) hm x)

def clutchMap (x : Sources e d r) :
    Twisted (big e d) r × Twisted (small e d) r →* (point e d x ⟶ point e d x) :=
  ((pairMap e d r).mapVertexGroup (spherePoint x.1,spherePoint x.2)).comp
    (atPair (big_two e d) (small_two e d) x.1 x.2)

theorem loop_map (hm : 2 ≤ m) (x : Sources e d r) :
    (loops e d hm x).toMonoidHom.comp (clutchMap e d x) = (faceNode r e d).clutch := by
  apply MonoidHom.ext
  intro u
  let J := boundaryJoin e d
  let y : nodePoint J (small_two e d) x ⟶ nodePoint J (small_two e d) x := (gerbe J (big_two e d) (small_two e d) r).map
    (atPair (big_two e d) (small_two e d) x.1 x.2 u)
  change nodeLoops J (big_two e d) (small_two e d) hm x
    ((reindexLoops e d x).symm (reindexLoops e d x y)) = _
  rw [MulEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (gerbe_group J (big_two e d) (small_two e d) hm x.1 x.2) u

theorem clutch_onto (hm : 2 ≤ m) (x : Sources e d r) : Function.Surjective (clutchMap e d x) := by
  intro z
  obtain ⟨u,hu⟩ := (faceNode r e d).clutch_onto (loops e d hm x z)
  exact ⟨u,(loops e d hm x).injective
    ((DFunLike.congr_fun (loop_map e d hm x) u).trans hu)⟩

theorem kernel (hm : 2 ≤ m) (x : Sources e d r) :
    (clutchMap e d x).ker = (faceNode r e d).relation.range := by
  rw [← Node.Branches.clutch_kernel, ← loop_map e d hm x]
  ext u
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,MonoidHom.comp_apply]
  exact ((loops e d hm x).map_eq_one_iff).symm

end Partitions

end LeanK6.Divisibility.Moduli
end
