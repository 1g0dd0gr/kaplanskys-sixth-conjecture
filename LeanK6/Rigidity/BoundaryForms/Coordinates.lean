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

public import LeanK6.Rigidity.BoundaryForms.Transition

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open Cochain Moduli Elliptic Topology Filter
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open ClosedHermitianForm (coords)
open BoundaryRigidity

variable {m r : ℕ} [NeZero r] (hm : 2 ≤ m)
    (E : LocalSystem (rootAtlas m r).Orb) (ss : E.Semisimple) (a : E.H)
local notation "Ω" => stack r hm

def pick (x : Stable m r) : Labelled m r := (labelled_surj x).choose

theorem picked (x : Stable m r) : (pick x).proj = x := (labelled_surj x).choose_spec

def bridge (x : Stable m r) : rootPoint (pick x).proj ⟶ rootPoint x :=
  eqToHom (congrArg rootPoint (picked x))

def fromLift (p : Labelled m r) : (Ω).K.E ≃L[ℝ] (Ω).K.E :=
  deckEquiv hm (root_paths hm (pick p.proj) p (bridge p.proj)) p

def baseField (x : Stable m r) : Tangent.RealMap (Ω).K.E (E.fiber (rootPoint x)) :=
  letI := Module.restrictScalars ℝ ℂ (E.fiber (rootPoint (pick x).proj))
  letI := IsScalarTower.restrictScalars ℝ ℂ (E.fiber (rootPoint (pick x).proj))
  letI := Module.restrictScalars ℝ ℂ (E.fiber (rootPoint x))
  letI := IsScalarTower.restrictScalars ℝ ℂ (E.fiber (rootPoint x))
  ((E.parallel (bridge x)).toLinearMap.restrictScalars ℝ).comp (atLift hm E a (pick x))

include ss in
theorem field_lift (p : Labelled m r) (v : (Ω).K.E) :
    baseField hm E a p.proj (fromLift hm p v) = atLift hm E a p v :=
  (congrArg (E.parallel (bridge p.proj))
    (overlap hm E ss a (pick p.proj) p (picked p.proj).symm v)).trans (E.parallel_T _ _)

include ss in
theorem field_unique (b : ∀ x : Stable m r, Tangent.RealMap (Ω).K.E (E.fiber (rootPoint x)))
    (h : ∀ p v, b (Bundle.TotalSpace.proj p) (fromLift hm p v) = atLift hm E a p v) :
    b = baseField hm E a := by
  funext x
  obtain ⟨p,rfl⟩ := labelled_surj x
  refine LinearMap.ext (fun v => ?_)
  obtain ⟨v,rfl⟩ := (fromLift hm p).surjective v
  exact (h p v).trans (field_lift hm E ss a p v).symm

include ss in
theorem field_class_iff :
    baseField hm E a = 0 ↔ a = 0 := by
  rw [← atLift_zero_iff hm E ss a]
  constructor
  · intro h p v
    rw [← field_lift hm E ss a p v,h]
    rfl
  · intro h
    exact (field_unique hm E ss a 0 (fun p v => (h p v).symm)).symm

def liftedJump {x y : Stable m r} (g : Gauge m r) (e : rotate g y = x) :
    rootPoint (pick x).proj ⟶ rootPoint (pick y).proj :=
  rootJump g ((congrArg (rotate g) (picked y)).trans (e.trans (picked x).symm))

theorem liftedJump_square {x y : Stable m r} (g : Gauge m r) (e : rotate g y = x) :
    liftedJump g e ≫ bridge y = bridge x ≫ rootJump g e := by
  have w {x y x' y' : Stable m r} (hx : x' = x) (hy : y' = y) (e : rotate g y = x) :
      rootJump g ((congrArg (rotate g) hy).trans (e.trans hx.symm)) ≫ eqToHom (congrArg rootPoint hy) =
      eqToHom (congrArg rootPoint hx) ≫ rootJump g e := by
    subst x' y'
    rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  exact w (picked x) (picked y) e

def jumping {x y : Stable m r} (g : Gauge m r) (e : rotate g y = x) : Twisted m r :=
  root_paths hm (pick x) (pick y) (liftedJump g e)

def tangentMap {x y : Stable m r} (g : Gauge m r) (e : rotate g y = x) : (Ω).K.E ≃L[ℝ] (Ω).K.E :=
  deckEquiv hm (jumping hm g e) (pick y)

include ss in
theorem field_jump {x y : Stable m r} (g : Gauge m r) (e : rotate g y = x) (v : (Ω).K.E) :
    baseField hm E a x (tangentMap hm g e v) = E.T (rootJump g e) (baseField hm E a y v) := by
  let z := atLift hm E a (pick y) v
  have h : atLift hm E a (pick x) (tangentMap hm g e v) = E.T (liftedJump g e) z :=
    jump_tangent hm E ss a (pick x) (pick y) g _ v
  change E.parallel (bridge x) _ = E.T (rootJump g e) (E.parallel (bridge y) z)
  rw [h]
  apply (E.parallel (bridge x)).symm.injective
  change E.T (bridge x) _ = E.T (bridge x) _
  rw [E.T_parallel,← E.comp,← liftedJump_square,E.comp,E.T_parallel]


end LeanK6.Divisibility.RootForms
end
