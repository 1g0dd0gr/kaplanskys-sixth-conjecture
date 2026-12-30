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

public import LeanK6.Moduli.RootStacks.Atlases.Uniform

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

open Presentations GeneralForms
variable {n : ℕ} [Fact (2 ≤ n)]
local notation "hm" => (Fact.out : 2 ≤ m)
local notation "hn" => (Fact.out : 2 ≤ n)
variable {F G : (rootAtlas m r).Orb ⥤ (rootAtlas n r).Orb}
    (φ : (roots (r:=r) (Fact.out : 2 ≤ m)).StackLift (roots (r:=r) (Fact.out : 2 ≤ n)) F) (ψ : (roots (r:=r) (Fact.out : 2 ≤ m)).StackLift (roots (r:=r) (Fact.out : 2 ≤ n)) G)

include φ in
theorem charted : Charted F :=
  (presents_roots m r).charted_of_onto (presents_roots n r) (rootResolution hm).onto φ

abbrev onCurves (F : (rootAtlas m r).Orb ⥤ (rootAtlas n r).Orb) :=
  conjugate fromCurves F toCurves

include φ in
theorem on_charted : Charted (onCurves F) :=
  from_charted.comp ((charted φ).comp to_charted)

def change_square (h : Charted F) :
    ChartIso (rootModel hm ⋙ F ⋙ toCurves) (realize m r ⋙ onCurves F) := by
  have e := Presentations.reverse (before (rootModel hm)
    (after rootComparison (h.comp to_charted)))
  rw [← to_square (m:=m) (r:=r)]
  exact e

def coordinate : ChartIso (Point.map φ.map ⋙ realize n r) (realize m r ⋙ onCurves F) := by
  refine compose (ChartIso.ofEq (congrArg (fun Z => Point.map φ.map ⋙ Z)
    (to_square (m:=n) (r:=r)).symm)) ?_
  exact Presentations.compose (after φ.square to_charted) (change_square (charted φ))

def curve_lift : (test m r).StackLift (test n r) (onCurves F) :=
  ⟨φ.map,φ.hol,coordinate φ⟩

include φ in
theorem curve_admissible : (canonical m r).Admissible (canonical n r) (onCurves F) :=
  (presents m r).admissible_map (presents n r) (on_charted φ) (curve_lift φ)

variable (L : LocalSystem (atlas n r).Orb) (ss : L.Semisimple) (c : L.H) (α : F ⟶ G)
include φ ψ

theorem curve_transport {x y : (atlas m r).Orb} (p : x ⟶ y) :
    ((canonical n r).lift L ss c).val _ _ ((onCurves G).map p) =
      L.parallel ((conjugatePath fromCurves α toCurves).app x)
        (((canonical n r).lift L ss c).val _ _ ((onCurves F).map p)) :=
  (display m r).transport (display n r) L ss c
    (on_charted φ) (on_charted ψ)
    (curve_lift φ) (curve_lift ψ) (conjugatePath fromCurves α toCurves) p

theorem period_transport (E : LocalSystem (rootAtlas n r).Orb) (tt : E.Semisimple) (a : E.H)
    {x y : (rootAtlas m r).Orb} (p : x ⟶ y) :
    ((rootCanonical hn).lift E tt a).val _ _ (G.map p) =
      E.parallel (α.app x) (((rootCanonical hn).lift E tt a).val _ _ (F.map p)) := by
  refine recover_transport rootComparison rootComparison (charted φ) (charted ψ) α E _
    (root_tested hn E tt a).1 p ?_
  rw [← from_representative E tt a]
  exact curve_transport φ ψ _ _ _ α (toCurves.map p)

end LeanK6.Divisibility.RootSpace
end

