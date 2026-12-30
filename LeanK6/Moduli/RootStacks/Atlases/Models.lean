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

public import LeanK6.Moduli.Stacks.Uniformization.ChangeModel
public import LeanK6.Rigidity.BoundaryForms.AtlasModel
public import LeanK6.Moduli.RootStacks.Atlases.Chart

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000

namespace LeanK6.Divisibility.RootSpace
open CategoryTheory LeanK6.PeriodMaps.Harmonic Orbifold
open LeanK6.PeriodMaps.Spheres LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Moduli.RootCurve NormalAction RootForms

variable {m n r : ℕ} [NeZero r] [Fact (2 ≤ m)] [Fact (2 ≤ n)]
local notation "hm" => (Fact.out : 2 ≤ m)
local notation "hn" => (Fact.out : 2 ≤ n)

def model (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] : Uniformization.Model (atlas m r).Orb :=
  (RootForms.Slice.rootGeometry r (Fact.out : 2 ≤ m)).change equivalence

variable {f : Twisted m r →* Twisted n r} (F : Slice (Fact.out : 2 ≤ m) (Fact.out : 2 ≤ n) f)

def chartComparison : F.base ⋙ toCurves ⟶ toCurves ⋙ onCurve F :=
  Functor.whiskerRight (Functor.whiskerRight
    (NatIso.ofComponents (fun x => asIso ((rootComparison (m:=m) (r:=r)).arrows.app x))
      (fun p => (rootComparison (m:=m) (r:=r)).arrows.naturality p)).inv F.base) toCurves

def chartSlice : (model m r).Slice (model n r) (onCurve F) :=
  Uniformization.Model.Slice.change equivalence F.geometric equivalence (chartComparison F)

theorem chartComparison_app (p : Labelled m r) :
    (chartComparison F).app (rootPoint p.proj) =
      toCurves.map (F.base.map (inv (atRoot p.proj))) := rfl

end LeanK6.Divisibility.RootSpace
end
