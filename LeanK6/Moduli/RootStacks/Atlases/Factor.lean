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

public import LeanK6.Moduli.RootStacks.Atlases.Families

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
variable {E : LocalSystem (rootAtlas m r).Orb} {L : LocalSystem (rootAtlas n r).Orb}
    (P : E.Flat (L.pull F.base)) (Q : (L.pull F.base).Flat E)

def baseSquare : ChartIso (onCurve F ⋙ fromCurves) (fromCurves ⋙ F.base) :=
  Presentations.before (fromCurves ⋙ F.base) rootComparison

def injection : (E.pull fromCurves).Flat ((L.pull fromCurves).pull (onCurve F)) :=
  RootForms.Chart.compose (P.restrict fromCurves) (L.backward (baseSquare F).arrows)

def retraction : ((L.pull fromCurves).pull (onCurve F)).Flat (E.pull fromCurves) :=
  RootForms.Chart.compose (L.forward (baseSquare F).arrows) (Q.restrict fromCurves)

theorem injection_apply (x : (atlas m r).Orb) (v : (E.pull fromCurves).fiber x) :
    (injection F P).app x v = L.T ((baseSquare F).arrows.app x)
      (P.app (fromCurves.obj x) v) := rfl

theorem injection_split
    (h : ∀ x v, Q.app x (P.app x v) = v) (x : (atlas m r).Orb)
    (v : (E.pull fromCurves).fiber x) : (retraction F Q).app x ((injection F P).app x v) = v := by
  change Q.app (fromCurves.obj x) (L.parallel ((baseSquare F).arrows.app x)
    (L.T ((baseSquare F).arrows.app x) (P.app _ v))) = _
  rw [L.parallel_T]
  exact h _ _

theorem injection_mono
    (h : ∀ x, Function.Injective (P.app x)) (x : (atlas m r).Orb) :
    Function.Injective ((injection F P).app x) :=
  (L.parallel ((baseSquare F).arrows.app x)).symm.injective.comp (h (fromCurves.obj x))

variable (a : L.H) (c : E.H) (e : L.pullH F.base a = P.pushH c)
include e

theorem injection_class :
    (L.pull fromCurves).pullH (onCurve F) (L.pullH fromCurves a) =
    (injection F P).pushH (E.pullH fromCurves c) := by
  refine (RootForms.Chart.compose_pull _ _ L a).trans ?_
  refine (RootForms.Chart.cancel L (baseSquare F).arrows _).symm.trans ?_
  rw [L.prism_class,injection,RootForms.Chart.composeH]
  refine congrArg (L.backward (baseSquare F).arrows).pushH ?_
  exact (RootForms.Chart.compose_pull _ _ L a).symm.trans
    ((congrArg ((L.pull F.base).pullH fromCurves) e).trans (P.restrictH fromCurves c))

variable (ss : E.Semisimple) (tt : L.Semisimple)
include ss tt

theorem injection_identity (b : RootCurve m r) (v : Directions m r) :
    pullback F (L.pull fromCurves) (intrinsic (L.pull fromCurves) (L.pullH fromCurves a)) b v =
      (injection F P).app (point b) (intrinsic (E.pull fromCurves) (E.pullH fromCurves c) b v) := by
  rw [pullback_eq F _ (from_admissible.semisimple L tt),injection_class F P a c e]
  exact natural _ (from_admissible.semisimple E ss) _
    ((slice_admissible F).semisimple _ (from_admissible.semisimple L tt)) (injection F P) b v

theorem factorization_iff (h : ∀ x, Function.Injective (P.app x)) (w : OneForm (E.pull fromCurves)) :
    (∀ (b : RootCurve m r) (v : Directions m r),
      intrinsic (L.pull fromCurves) (L.pullH fromCurves a) ((mapCurves F).obj b)
        (differential F b v) = (injection F P).app (point b) (w b v)) ↔
      w = intrinsic (E.pull fromCurves) (E.pullH fromCurves c) := by
  constructor
  · intro k
    funext b
    exact LinearMap.ext fun v => injection_mono F P h (point b)
      ((k b v).symm.trans (injection_identity F P a c e ss tt b v))
  · rintro rfl
    exact injection_identity F P a c e ss tt

end LeanK6.Divisibility.RootSpace
end

