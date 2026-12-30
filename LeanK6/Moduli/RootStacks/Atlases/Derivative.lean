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

public import LeanK6.Moduli.RootStacks.Atlases.Speeds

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

def localDerivative (x : Room m r) : Directions m r →L[ℝ] Directions n r :=
  (action (branch F x)).toContinuousLinearMap.comp (tangent F x)

theorem localDerivative_apply (x : Room m r) (v : Directions m r) :
    localDerivative F x (identify x v) = action (branch F x)
      (identify (target F x) (F.direction x.label v)) := by
  change action _ (identify _ (F.direction _ ((identify x).symm (identify x v)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem natural_derivative (x y : Room m r) (a : x.base ⟶ y.base) (v : Directions m r) :
    localDerivative F x (action a v) = action (changeMap F a) (localDerivative F y v) := by
  obtain ⟨v,rfl⟩ := (identify y).surjective v
  rw [←compatibility x y,localDerivative_apply,chain_changes,compatibility,localDerivative_apply,
    ← action_comp,←branch_square,action_comp]

def differential (b : RootCurve m r) := localDerivative F (frame b)

theorem independent (x : Room m r) (v : Directions m r) :
    differential F x.base v = localDerivative F x v := by
  have h := natural_derivative F (frame x.base) x (𝟙 x.base) v
  have e : changeMap F (𝟙 x.base) = 𝟙 (image F x.base) := (mapCurves F).map_id _
  exact (congrArg (localDerivative F (frame x.base)) (action_id x.base v).symm).trans
    (h.trans ((congrArg (fun u => action u (localDerivative F x v)) e).trans
      (action_id (image F x.base) _)))

theorem differential_action {b d : RootCurve m r} (a : b ⟶ d) (v : Directions m r) :
    differential F b (action a v) = action ((mapCurves F).map a) (differential F d v) :=
  natural_derivative F (frame b) (frame d) a v

theorem differential_lift (x : Room m r) (v : Directions m r) :
    differential F x.base (identify x v) = action (branch F x)
      (identify (target F x) (F.direction x.label v)) := by
  rw [independent,localDerivative_apply]

variable (L : LocalSystem (atlas n r).Orb) (ss : L.Semisimple) (a : L.H)

def pullback (w : OneForm L) : OneForm (L.pull (onCurve F)) :=
  fun b => (w ((mapCurves F).obj b)).comp (differential F b).toLinearMap

theorem pullback_apply (w : OneForm L) (b : RootCurve m r) (v : Directions m r) :
    pullback F L w b v = w ((mapCurves F).obj b) (differential F b v) := rfl

theorem pullback_invariant (w : OneForm L) (h : Invariant L w) :
    Invariant (L.pull (onCurve F)) (pullback F L w) := by
  intro b d u v
  rw [pullback_apply,pullback_apply,differential_action,h]
  exact congrArg (fun p => L.T p (w _ (differential F d v))) (change_jump F u).symm

theorem pullback_at (w : OneForm L) (h : Invariant L w) (x : Room m r) (v : Directions m r) :
    pullback F L w x.base v = pullAt F L w x v := by
  obtain ⟨v,rfl⟩ := (identify x).surjective v
  rw [pullback_apply,differential_lift,pull_apply,branch_jump]
  exact h (branch F x) _

include ss

theorem pullback_eq :
    pullback F L (intrinsic L a) = intrinsic (L.pull (onCurve F)) (L.pullH (onCurve F) a) := by
  refine Eq.trans ?_ (pull_eq F L ss a)
  funext b
  exact LinearMap.ext fun v => pullback_at F L _ (invariant L ss a) (frame b) v

theorem pullback_computes :
    Computes (L.pull (onCurve F)) (L.pullZ (onCurve F) ((canonical n r).lift L ss a))
      (pullback F L (intrinsic L a)) := by
  rw [pullback_eq F L ss,← (slice_admissible F).pull L ss a]
  exact computes _ _ _

theorem vanishes_iff :
    pullback F L (intrinsic L a) = 0 ↔ L.pullH (onCurve F) a = 0 := by
  rw [pullback_eq F L ss,intrinsic_zero _ ((slice_admissible F).semisimple L ss)]

end LeanK6.Divisibility.RootSpace
end

