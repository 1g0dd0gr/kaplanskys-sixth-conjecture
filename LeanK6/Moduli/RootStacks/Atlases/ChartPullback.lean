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

public import LeanK6.Moduli.RootStacks.Atlases.Models
public import LeanK6.Moduli.Stacks.Uniformization.HolomorphicFamily

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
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

variable (E : LocalSystem (atlas n r).Orb) (ss : E.Semisimple) (c : E.H)

theorem chart_direction (p : Labelled m r) (v : Directions m r) :
    ((chartSlice F).pull E ss c ()).val (spherePoint p) v =
      E.T (toCurves.map (F.base.map (atRoot p.proj) ≫ F.compare p))
        (atLift hn (E.pull toCurves) (E.pullH toCurves c) (F.lift p) (F.direction p v)) := by
  have t := to_admissible.semisimple E ss
  refine (Uniformization.Model.Slice.evaluate_change (equivalence (m:=m) (r:=r)) F.geometric
    (equivalence (m:=n) (r:=r)) (chartComparison F) E ss t c () (spherePoint p) v).trans ?_
  change E.parallel ((chartComparison F).app (rootPoint p.proj))
    ((F.geometric.pull (E.pull toCurves) t (E.pullH toCurves c) ()).val (spherePoint p) v) = _
  rw [chartComparison_app,F.pull_target]
  change E.T (Groupoid.inv (toCurves.map (F.base.map (inv (atRoot p.proj)))))
    (E.T (toCurves.map (Groupoid.inv (inv (F.compare p)))) _) = _
  simp only [Groupoid.inv_eq_inv,Functor.map_inv,IsIso.inv_inv,Functor.map_comp,E.comp]

theorem read_pullback (x : Room m r) (v : Directions m r) :
    pullback F E (intrinsic E c) x.base (identify x v) =
      (E.pull (onCurve F)).parallel (shift x)
        (((chartSlice F).pull E ss c ()).val (spherePoint x.label) v) := by
  rw [pullback_at F E _ (invariant E ss c) x,pull_apply,intrinsic_apply E ss,form_apply,
    toTarget,E.comp]
  erw [E.T_parallel]
  rw [chart_direction]
  change E.T (comparison F x) _ = E.T ((onCurve F).map (Groupoid.inv (shift x)))
    (E.T (toCurves.map (F.base.map (atRoot x.label.proj) ≫ F.compare x.label)) _)
  have eq : comparison F x = (onCurve F).map (Groupoid.inv (shift x)) ≫
      toCurves.map (F.base.map (atRoot x.label.proj) ≫ F.compare x.label) := by
    simp only [comparison,atLabel,onCurve,onCurves,Presentations.conjugate,Functor.comp_map,
      Functor.map_comp,Category.assoc]
  rw [eq]
  exact E.comp _ _ _

end LeanK6.Divisibility.RootSpace
end
