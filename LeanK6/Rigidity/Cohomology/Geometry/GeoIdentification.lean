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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoAdjacent

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The colored Artin presentation of the configuration space

The group is identified with the fundamental group of the space of
colored configurations.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
open LeanK6.ColoredSpheres.Braid DiskBraids
variable {m : ℕ}


namespace Sheet

theorem motion_ext {G : Type*} [Group G] {f g : Ordinary m →* G}
    (h : ∀ s, f (motion s) = g (motion s)) : ∀ x, f x = g x := by
  intro x
  change x ∈ f.eqLocus g
  rw [generate (f.eqLocus g) h]
  trivial

theorem read_lift (g : Disk m) : read m ((coherent m).lift g) = g := by
  induction g using disk_induction with
  | one => rw [map_one,map_one]
  | atom i =>
    by_cases h : i+1 < m
    · let a : Edge m := ⟨i,h⟩
      exact (congrArg (read m) ((coherent m).lift_gen a)).trans
        ((motion_read a.s).trans (positive.edge a))
    · rw [(relations m).small i (le_of_not_gt h),map_one,map_one]
  | inv g ih => rw [map_inv,map_inv,ih]
  | mul g h ih ik => rw [map_mul,map_mul,ih,ik]

theorem lift_read (g : Ordinary m) : (coherent m).lift (read m g) = g := by
  apply motion_ext (f:= (coherent m).lift.comp (read m))
    (g:=MonoidHom.id (Ordinary m)) _ g
  intro s
  rw [MonoidHom.comp_apply,motion_read,Coherent.lift_positive]
  rfl

theorem read_track (g : Ordinary m) :
    positions m (read m g) = (full m).track (origin m) g := by
  apply motion_ext (f:=(positions m).comp (read m)) (g:=(full m).track (origin m)) _ g
  intro s
  rw [MonoidHom.comp_apply,motion_read,positions_positive,motion_track]

end Sheet

def identification (m : ℕ) : Identification m where
  e := { Sheet.read m with
    invFun := (Sheet.coherent m).lift
    left_inv := Sheet.lift_read
    right_inv := Sheet.read_lift }
  ends := Sheet.read_track

variable {α : Type*} (p : List α)

def artin : FundamentalGroup (Configuration p) (base p) ≃* colored p :=
  Identification.coloredEquiv p (identification p.length)

theorem artin_erase (g : LoopGroup p) :
    (artin p g).val = Sheet.read p.length (erase (young p.get) (origin p.length) g) := rfl

theorem artin_track (g : LoopGroup p) :
    positions p.length (artin p g).val =
      ((action (young p.get)).track (origin p.length) g).val :=
  Identification.colored_endpoint p (identification p.length) g

end LeanK6.PeriodMaps.Sphere.Geo
