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

public import LeanK6.Moduli.Stacks.NormalAction.Change
public import LeanK6.Moduli.RootStacks.Atlases.Differential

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

open RootForms
local notation "hm" => (Fact.out : 2 ≤ m)
local notation "Ω" => (stack r (Fact.out : 2 ≤ m))
open BoundaryRigidity
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
open Presentations GeneralForms
variable {n : ℕ} [Fact (2 ≤ n)]
local notation "hn" => (Fact.out : 2 ≤ n)
variable {f : Twisted m r →* Twisted n r}
    (F : Slice (Fact.out : 2 ≤ m) (Fact.out : 2 ≤ n) f)

open NormalAction

def rootsDisplay (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :
    Display (labelledSpace r (Fact.out : 2 ≤ m)) (rootAtlas m r) :=
  ⟨rootModel (Fact.out : 2 ≤ m),presents_roots m r⟩

variable (E : LocalSystem (rootAtlas m r).Orb) (ss : E.Semisimple) (a : E.H)

theorem roots_canonical : (rootCanonical hm).lift E ss a =
    (rootsDisplay m r).presents.canonical.lift E ss a :=
  (rootsDisplay m r).presents.recognize (root_tested hm E ss a)
    ss ((rootCanonical hm).represents E ss a)

theorem roots_omega (p : Labelled m r) :
    (sphereNormal r hm).omega (E.pull (rootsDisplay m r).toAtlas)
      ((rootsDisplay m r).admissible.semisimple E ss)
      (E.pullH (rootsDisplay m r).toAtlas a) (spherePoint p) = atLift hm E a p := by
  have t := (rootsDisplay m r).agrees E ss a (modelPoint p)
  rw [← roots_canonical E ss a] at t
  have w : (sphereNormal r hm).potential (E.pull (rootsDisplay m r).toAtlas)
      ((sphereNormal r hm).canonical.lift _ ((rootsDisplay m r).admissible.semisimple E ss)
        (E.pullH (rootsDisplay m r).toAtlas a)) (spherePoint p) =ᶠ[𝓝 (0 : Directions m r)]
      fun z => RootForms.lifted hm E a p ((Ω).K.c p z) p :=
    t.mono fun z h => h.trans (model_edge hm E ss a p ((Ω).K.c p z))
  exact GeneralForms.derivative_congr w

theorem compare_forms (L : LocalSystem (rootAtlas n r).Orb) (tt : L.Semisimple) (b : L.H)
    (p : Labelled m r) (v : Directions m r) :
    atLift hn L b (F.lift p) (F.direction p v) =
      L.parallel (F.compare p) (atLift hm (L.pull F.base) (L.pullH F.base b) p v) := by
  rw [← roots_omega L tt,← roots_omega _ (F.admissible.semisimple L tt)]
  exact (rootsDisplay m r).pull_point (rootsDisplay n r) F.chart F.hol
    (F:=F.base) F.iso.hom L tt b (F.admissible.semisimple L tt) (spherePoint p) v

end LeanK6.Divisibility.RootSpace
end

