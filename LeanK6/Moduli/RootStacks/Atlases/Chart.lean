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

public import LeanK6.Moduli.RootStacks.Atlases.Factor
public import LeanK6.Rigidity.BoundaryForms.ChartPull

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

variable (L : LocalSystem (rootAtlas n r).Orb) (ss : L.Semisimple) (a : L.H)

abbrev pullForm :=
  pullback F (L.pull fromCurves) (intrinsic (L.pull fromCurves) (L.pullH fromCurves a))

def arrow (x : Room m r) :
    fromCurves.obj ((onCurve F).obj (point x.base)) ⟶ F.base.obj (rootPoint x.label.proj) :=
  (baseSquare F).arrows.app (point x.base) ≫ F.base.map (atLabel x)

theorem comparison_class :
    (L.pull fromCurves).pullH (onCurve F) (L.pullH fromCurves a) =
    (L.backward (baseSquare F).arrows).pushH
      ((L.pull F.base).pullH fromCurves (L.pullH F.base a)) := by
  refine (RootForms.Chart.compose_pull _ _ L a).trans ?_
  refine (RootForms.Chart.cancel L (baseSquare F).arrows _).symm.trans ?_
  rw [L.prism_class]
  exact congrArg (L.backward (baseSquare F).arrows).pushH
    (RootForms.Chart.compose_pull _ _ L a).symm

include ss

theorem read_comparison (b : RootCurve m r) (v : Directions m r) :
    pullForm F L a b v = L.T ((baseSquare F).arrows.app (point b))
      (intrinsic ((L.pull F.base).pull fromCurves)
        ((L.pull F.base).pullH fromCurves (L.pullH F.base a)) b v) := by
  rw [pullForm,pullback_eq _ _ (from_admissible.semisimple L ss),comparison_class]
  exact natural _ (from_admissible.semisimple _ (F.admissible.semisimple L ss)) _
    ((slice_admissible F).semisimple _ (from_admissible.semisimple L ss))
    (L.backward (baseSquare F).arrows) b v

theorem read_label (x : Room m r) (v : Directions m r) :
    pullForm F L a x.base (identify x v) = L.T (arrow F x)
      (atLift hm (L.pull F.base) (L.pullH F.base a) x.label v) := by
  rw [read_comparison _ L ss,at_label _ (F.admissible.semisimple L ss),arrow,L.comp]
  rfl

theorem read_chart (x : Room m r) {C : Tree m} (P : Patch C x.label)
    {D : Tree n} (Q : Patch D (F.lift x.label)) (v : C.Data) :
    pullForm F L a x.base (identify x ((P.tangent hm).symm v)) =
      L.T (arrow F x) (F.chartPull L a P Q v) := by
  rw [read_label _ L ss,F.chart_pullback L ss,chart_lift hm _ (F.admissible.semisimple L ss)]

theorem chart_iff :
    pullForm F L a = 0 ↔ ∀ {C : Tree m} {p : Labelled m r} (P : Patch C p)
      {D : Tree n} (Q : Patch D (F.lift p)) (v : C.Data), F.chartPull L a P Q v = 0 := by
  constructor
  · intro h C p P D Q v
    let x := Room.home p
    apply (L.parallel (arrow F x)).symm.injective
    exact (read_chart F L ss a x P Q v).symm.trans ((show pullForm F L a x.base
      (identify x ((P.tangent hm).symm v)) = 0 by rw [h];rfl).trans (map_zero _).symm)
  intro h
  funext b
  obtain ⟨x,rfl⟩ := Room.left.onto b
  refine LinearMap.ext fun v => ?_
  obtain ⟨v,rfl⟩ := (identify x).surjective v
  obtain ⟨P⟩ := Patch.exists_at x.label
  obtain ⟨Q⟩ := Patch.exists_at (F.lift x.label)
  obtain ⟨v,rfl⟩ := (P.tangent hm).symm.surjective v
  exact (read_chart F L ss a x P Q v).trans ((congrArg (L.T (arrow F x)) (h P Q v)).trans
    (map_zero _))

theorem pullForm_zero : pullForm F L a = 0 ↔ L.pullH F.base a = 0 :=
  (chart_iff F L ss a).trans (F.chart_zero L ss a)

end LeanK6.Divisibility.RootSpace
end

