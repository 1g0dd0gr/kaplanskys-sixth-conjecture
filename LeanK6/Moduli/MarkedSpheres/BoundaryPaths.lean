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

public import LeanK6.Moduli.MarkedSpheres.ComponentAtlas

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
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}
namespace Grafted
variable {t s n a : ℕ} (J : Join t s n a)
  [NeZero r] (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)

def normalizedPoint (x : Pair t s r) : (productAtlas J ht hs r).Orb :=
  (productAtlas J ht hs r).vertex (⟨x⟩ : Action.Chart (normalized J ht hs r))

def nodePoint (x : Pair t s r) : (componentAtlas J r).Orb :=
  (componentAtlas J r).vertex (⟨clutchPoint J hs x⟩ : Action.Chart (component J r))

def normalizedPaths (x y : Pair t s r) :
    (normalizedPoint J ht hs x ⟶ normalizedPoint J ht hs y) ≃ (rotations J r).Glued :=
  let F := normalized J ht hs r
  { toFun := fun p => Point.label ((Action.labels F).map p)
    invFun := fun g => Action.route F ⟨x⟩ ⟨y⟩ g
    left_inv := fun p => Action.reconstruct F p
    right_inv := fun g => Action.label_route F ⟨x⟩ ⟨y⟩ g }

def nodeProjection (x y : Pair t s r) :
    (normalizedPoint J ht hs x ⟶ normalizedPoint J ht hs y) ≃
    (nodePoint J hs x ⟶ nodePoint J hs y) :=
  letI := normalization_equiv J ht hs hn (r:=r)
  (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (normalization J ht hs r).induced).homEquiv

def nodePaths (x y : Pair t s r) :
    (nodePoint J hs x ⟶ nodePoint J hs y) ≃ (rotations J r).Glued :=
  (nodeProjection J ht hs hn x y).symm.trans (normalizedPaths J ht hs x y)

theorem node_paths_apply (x y : Pair t s r)
    (p : normalizedPoint J ht hs x ⟶ normalizedPoint J ht hs y) :
    nodePaths J ht hs hn x y ((normalization J ht hs r).induced.map p) =
      normalizedPaths J ht hs x y p :=
  congrArg (normalizedPaths J ht hs x y) ((nodeProjection J ht hs hn x y).symm_apply_apply p)

theorem node_paths_comp (x y z : Pair t s r)
    (p : nodePoint J hs x ⟶ nodePoint J hs y)
    (q : nodePoint J hs y ⟶ nodePoint J hs z) :
    nodePaths J ht hs hn x z (p ≫ q) = nodePaths J ht hs hn x y p * nodePaths J ht hs hn y z q := by
  obtain ⟨p,rfl⟩ := (nodeProjection J ht hs hn x y).surjective p
  obtain ⟨q,rfl⟩ := (nodeProjection J ht hs hn y z).surjective q
  change nodePaths J ht hs hn x z ((normalization J ht hs r).induced.map p ≫
    (normalization J ht hs r).induced.map q) =
      nodePaths J ht hs hn x y ((normalization J ht hs r).induced.map p) *
      nodePaths J ht hs hn y z ((normalization J ht hs r).induced.map q)
  rw [← CategoryTheory.Functor.map_comp, node_paths_apply, node_paths_apply, node_paths_apply]
  exact Action.label_comp _ _ _

def nodeLoops (x : Pair t s r) :
    (nodePoint J hs x ⟶ nodePoint J hs x) ≃* (rotations J r).Glued where
  __ := nodePaths J ht hs hn x x
  map_mul' := node_paths_comp J ht hs hn x x x

end Grafted

end LeanK6.Divisibility.Moduli
end
