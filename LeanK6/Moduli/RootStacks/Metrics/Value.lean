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
public import LeanK6.Moduli.RootStacks.Metrics.Triangle
public import LeanK6.Moduli.RootStacks.Atlases.Intrinsic
public import LeanK6.Moduli.Stacks.Uniformization.Comparison

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 9500
set_option synthInstance.maxHeartbeats 135000

namespace LeanK6.Divisibility.RootMetric
open Filter Topology Metric
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal

open LeanK6.PeriodMaps.Spheres LeanK6.PeriodMaps.Harmonic
open Algebraic RootAlgebra Moduli Moduli.RootCurve RootSpace
open CategoryTheory LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)]

open RootComparison.Etale.Bundled
local notation "M" => presentation m r
local notation "K" => kahler (m:=m) (r:=r) Fact.out
open Presentations NormalAction Orbifold RootComparison
open scoped unitInterval

local notation "U" => Algebraic.Presentation.atlas (presentation m r)
local notation "C₀" => RootSpace.atlas m r
local notation "S" => sphereAtlas m r
local notation "R" => refinement m r
local notation "D" => Fibered.PositiveFormStack.metric (metricStack m r) ()
local notation "N" => sphereNormal r (Fact.out : 2 ≤ m)

local notation "L" => labelledSpace r (Fact.out : 2 ≤ m)
local notation "W" => display m r

variable (x : (presentation m r).Obj)

local notation "π₀" => Presentation.point (presentation m r) x

variable (E : LocalSystem (RootSpace.atlas m r).Orb) (s : E.Semisimple) (a : E.H)

theorem parts (ss : E.Semisimple) : (E.pull (curves m r)).Semisimple := by
  let f := (algebraicComparison m r).functor
  exact fun u => (ss _).onto (f:=f.mapVertexGroup u) (fun g => f.map_surjective g)

theorem seen (v : (M).V) :
    (D).normal.omega (E.pull (curves m r)) (parts E s) (E.pullH (curves m r) a)
      ((U).vertex x) v =
    E.parallel (traceAt x)
      ((N).omega (E.pull (labels m r)) ((W).admissible.semisimple E s)
        (E.pullH (labels m r) a) (spherePoint (place x 0).label) ((analyticBranch x).tangent v)) := by
  have k := analytic.comparison (𝟭 (U).Orb) (labels m r) (curves m r) traceLabels E
    ((W).admissible.semisimple E s) a (parts E s)
  have t := DFunLike.congr_fun (congrFun (congrArg Subtype.val k) ((U).vertex x)) v
  obtain ⟨b,rfl⟩ := E.class_surjective a
  refine t.trans ?_
  have f := analytic.formula (E.pull (labels m r)) ((W).admissible.semisimple E s)
    (E.pullH (labels m r) (E.classOf b)) (analyticBranch x) v
  refine (congrArg (E.parallel (traceLabels.app ((U).vertex x))) f).trans ?_
  rw [← triangle,E.parallel_comp]
  exact congrArg (E.parallel (traceAt x)) (E.parallel_T ((labels m r).map (towards x)) _)

def atCurve : point (place x 0).base ⟶ (curves m r).obj ((U).vertex x) :=
  RootSpace.jump (eqToHom (base_place x)) ≫ overChart x

def pushVector : (M).V → Directions m r := fun v =>
  RootSpace.identify (place x 0) ((analyticBranch x).tangent v)

theorem all_vectors : Function.Surjective (pushVector x) :=
  (RootSpace.identify (place x 0)).surjective.comp (tangent_onto x)

theorem read_form (v : (M).V) :
    (D).normal.omega (E.pull (curves m r)) (parts E s) (E.pullH (curves m r) a)
      ((U).vertex x) v =
    E.parallel (atCurve x) (intrinsic E a (place x 0).base (pushVector x v)) := by
  rw [seen x E s a,pushVector,intrinsic_apply E s,on_labels E s]
  exact E.parallel_comp (RootSpace.shift (place x 0)) (atCurve x) _

theorem reaches (b : RootCurve m r) :
    ∃ y : (M).Obj, Nonempty ((place y 0).base ⟶ b) := by
  obtain ⟨u,_,h,ch,p,_⟩ := chartCovers m r b
  let y := (M).point.symm (ch ⟨b,h⟩)
  exact ⟨y,⟨eqToHom (base_place y) ≫ p ⟨b,h⟩⟩⟩

end LeanK6.Divisibility.RootMetric
end
