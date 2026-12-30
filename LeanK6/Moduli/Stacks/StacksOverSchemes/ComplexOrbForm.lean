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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.ComplexOrbFlat

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
set_option synthInstance.maxSize 7000

universe u v

namespace Stack
open Orbifold
open scoped CategoryTheory.Prod Classical

attribute [local instance] InnerProductSpace.complexToReal

abbrev ComplexForm (T : Stack.{u,v}) (L : LocalSystem T.ComplexOrb) :=
  ∀ x : T.ComplexOrb, GeneralForms.RealMap (T.Tangent (T.toPoint x)) (L.fiber x)

def complexTransport (T : Stack.{u,v}) {L M : LocalSystem T.ComplexOrb}
    (P : L.Flat M) (w : T.ComplexForm L) : T.ComplexForm M := fun x =>
  letI := Module.restrictScalars ℝ ℂ (L.fiber x)
  letI := Module.restrictScalars ℝ ℂ (M.fiber x)
  letI := IsScalarTower.restrictScalars ℝ ℂ (L.fiber x)
  letI := IsScalarTower.restrictScalars ℝ ℂ (M.fiber x)
  ((P.app x).restrictScalars ℝ).comp (w x)

theorem complexTransport_apply (T : Stack.{u,v}) {L M : LocalSystem T.ComplexOrb}
    (P : L.Flat M) (w : T.ComplexForm L) (x : T.ComplexOrb) (v : T.Tangent (T.toPoint x)) :
    T.complexTransport P w x v = P.app x (w x v) := rfl

variable {A D Z : Stack.{u,v}} (f : Map A D Z)

variable (E : LocalSystem Z.Orb) (ss : E.Semisimple) (ω : Z.OneForm E)
    (hω : Z.Canonical E ss ω) {d e : D.points} (γ : D.Path d e)

def complexPullback (d : D.points) :
    A.ComplexForm ((E.pull Z.toOrb).pull (complexSlice f d)) := fun x =>
  let y := A.equivalence.inverse.obj (A.toPoint x)
  let u := pullback f E ω (D.asVertex.obj d) y.1 ((A.part y.1).atlas.vertex y.2)
  let p := (E.forward (complexComparison f d).hom).app x
  letI := Module.restrictScalars ℝ ℂ ((E.pull (A.toOrb ⋙ slice f (D.asVertex.obj d))).fiber x)
  letI := Module.restrictScalars ℝ ℂ ((E.pull (complexSlice f d ⋙ Z.toOrb)).fiber x)
  letI := IsScalarTower.restrictScalars ℝ ℂ ((E.pull (A.toOrb ⋙ slice f (D.asVertex.obj d))).fiber x)
  letI := IsScalarTower.restrictScalars ℝ ℂ ((E.pull (complexSlice f d ⋙ Z.toOrb)).fiber x)
  (p.restrictScalars ℝ).comp u

theorem complexPullback_at (d : D.points) (x : A.points) (v : A.Tangent x) :
    complexPullback f E ω d (A.complexPoints.obj x) v = pullAt f E ω d x v := rfl

include hω in
theorem lemma_4_1_complex :
    complexPullback f E ω e =
      A.complexTransport (complexParallel f (E.pull Z.toOrb) γ) (complexPullback f E ω d) := by
  funext x
  apply LinearMap.ext
  exact lemma_4_1_complex_at f E ss ω hω γ (A.toPoint x)

end Stack

end LeanK6.Divisibility.Algebraic.Fibered
end
