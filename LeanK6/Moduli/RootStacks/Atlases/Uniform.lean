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

public import LeanK6.Moduli.RootStacks.Atlases.Canonical
public import LeanK6.Moduli.Stacks.NormalAction.Spheres
public import LeanK6.Moduli.Stacks.NormalAction.Conjugate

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


open NormalAction

def display (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :
    Display (labelledSpace r (Fact.out : 2 ≤ m)) (atlas m r) :=
  ⟨realize m r,presents m r⟩

abbrev labels (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :
    (sphereAtlas m r).Orb ⥤ (atlas m r).Orb := (display m r).toAtlas

theorem canonical_on_labels (E : LocalSystem (atlas m r).Orb) (ss : E.Semisimple) (a : E.H) :
    (sphereNormal r (Fact.out : 2 ≤ m)).canonical.lift (E.pull (labels m r))
      ((display m r).admissible.semisimple E ss) (E.pullH (labels m r) a) =
    E.pullZ (labels m r) ((canonical m r).lift E ss a) :=
  (display m r).equal E ss a

end LeanK6.Divisibility.RootSpace
end

