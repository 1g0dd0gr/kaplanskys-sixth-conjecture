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

public import LeanK6.Moduli.MarkedSpheres.PartitionLoops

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

open scoped CategoryTheory.Prod

theorem ambient_change (x y : Sources e d r)
    (u : nodePoint (boundaryJoin e d) (small_two e d) x ⟶
      nodePoint (boundaryJoin e d) (small_two e d) y) :
    ((cut e d).ambient r).induced.map ((reindexMap e d r).induced.map u) =
      (rootMarking r (position e d).braid).induced.map
        ((Grafted.ambient (boundaryJoin e d) r).induced.map u) := by
  have a := Presentation.composition (rename e d r) (rename_presentation e d).cont
    ((cut e d).includeCut r) continuous_subtypeVal u
  have b := Presentation.composition (toStable (boundaryJoin e d) r) continuous_subtypeVal
    (rootedMarking r (position e d).braid) (continuous_const_smul (position e d).braid :
      Continuous (fun z : Stable m r => (position e d).braid • z)) u
  exact a.trans b.symm

def includeLoops (hm : 2 ≤ m) (x : Sources e d r) : (point e d x ⟶ point e d x) →* Twisted m r :=
  (root_loops hm (faceLift e d x.1 x.2)).toMonoidHom.comp
    (((cut e d).ambient r).induced.mapVertexGroup (point e d x))

theorem inclusion_clutch (hm : 2 ≤ m) (x : Sources e d r) :
    (includeLoops e d hm x).comp (clutchMap e d x) = faceHom r e d := by
  let J := boundaryJoin e d
  let ht := big_two e d
  let hs := small_two e d
  apply MonoidHom.ext
  rintro ⟨g,k⟩
  let u := (sphere_paths ht x.1 x.1).symm g
  let v := (sphere_paths hs x.2 x.2).symm k
  let c := (position e d).braid
  change root_paths hm (c • J.glue x.1 x.2) (c • J.glue x.1 x.2)
      (((cut e d).ambient r).induced.map ((reindexMap e d r).induced.map
        ((gerbe J ht hs r).map (u ×ₘ v)))) = _
  rw [ambient_change e d x x,gerbe_ambient J ht hs hm,root_marking_paths,
    root_paths_project,sphere_clutch_paths J ht hs]
  unfold u v
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

theorem inclusion_eq (hm : 2 ≤ m) (x : Sources e d r) :
    includeLoops e d hm x =
    (faceIncl e d (MonoidHom.id (Twisted m r))).comp (loops e d hm x).toMonoidHom := by
  apply MonoidHom.ext
  intro g
  obtain ⟨u,rfl⟩ := clutch_onto e d hm x g
  have a := DFunLike.congr_fun (inclusion_clutch e d hm x) u
  rw [MonoidHom.comp_apply] at a
  have b := DFunLike.congr_fun (loop_map e d hm x) u
  rw [MonoidHom.comp_apply] at b
  rw [a,MonoidHom.comp_apply,b,faceIncl_clutch]
  rfl

end Partitions

end LeanK6.Divisibility.Moduli
end
