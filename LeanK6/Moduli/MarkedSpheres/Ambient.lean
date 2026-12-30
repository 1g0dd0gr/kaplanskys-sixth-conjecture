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

public import LeanK6.Moduli.MarkedSpheres.BoundaryPaths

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

def ambient (r : ℕ) [NeZero r] : Atlas.Map (componentAtlas J r) (rootAtlas n r) :=
  Presentation.atlasMap (toStable J r) continuous_subtypeVal

def ambientLift (r : ℕ) [NeZero r] : Atlas.Map (productAtlas J ht hs r) (sphereAtlas n r) :=
  Presentation.atlasMap (B:=labelled n r) (inclusion J ht hs) (inclusion_continuous J ht hs)

theorem ambient_square (x y : Pair t s r) (p : normalizedPoint J ht hs x ⟶ normalizedPoint J ht hs y) :
    (ambient J r).induced.map ((normalization J ht hs r).induced.map p) =
      (rootProjection n r).induced.map ((ambientLift J ht hs r).induced.map p) := by
  have a := Presentation.composition (realize J ht hs) (realize_cont J ht hs)
    (toStable J r) continuous_subtypeVal p
  have b := Presentation.composition (inclusion J ht hs) (inclusion_continuous J ht hs)
    comparisonMap Labelled.isCoveringMap.continuous p
  exact a.trans b.symm

theorem ambient_lift_paths (x y : Pair t s r)
    (p : normalizedPoint J ht hs x ⟶ normalizedPoint J ht hs y) :
    sphere_paths hn (J.glue x.1 x.2) (J.glue y.1 y.2) ((ambientLift J ht hs r).induced.map p) =
      jointIncl J r (normalizedPaths J ht hs x y p) :=
  Action.label_map (inclusion J ht hs (r:=r))
    (continuous_induced_rng.mpr ((inclusion_continuous J ht hs).comp
      (Action.chartHomeo (normalized J ht hs r)).continuous)) p

theorem ambient_paths (x y : Pair t s r) (p : nodePoint J hs x ⟶ nodePoint J hs y) :
    root_paths hn (J.glue x.1 x.2) (J.glue y.1 y.2) ((ambient J r).induced.map p) =
      jointIncl J r (nodePaths J ht hs hn x y p) := by
  obtain ⟨q,rfl⟩ := (nodeProjection J ht hs hn x y).surjective p
  change root_paths hn (J.glue x.1 x.2) (J.glue y.1 y.2)
    ((ambient J r).induced.map ((normalization J ht hs r).induced.map q)) =
      jointIncl J r (nodePaths J ht hs hn x y ((normalization J ht hs r).induced.map q))
  rw [ambient_square,root_paths_project,ambient_lift_paths,node_paths_apply]

theorem ambient_loops (x : Pair t s r) :
    (root_loops hn (J.glue x.1 x.2)).toMonoidHom.comp
      ((ambient J r).induced.mapVertexGroup (nodePoint J hs x)) =
    (jointIncl J r).comp (nodeLoops J ht hs hn x).toMonoidHom :=
  MonoidHom.ext (ambient_paths J ht hs hn x x)

end Grafted

end LeanK6.Divisibility.Moduli
end
