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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.OrderedMarkings

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000

namespace LeanK6.Divisibility.Algebraic.Fibered.PositiveFormStack.Points
open CategoryTheory Orbifold
open scoped CategoryTheory.Prod Classical

attribute [local instance] InnerProductSpace.complexToReal

universe u v

variable {A D Z : PositiveFormStack.{u,v}}

abbrev Covector (E : System A) (x : A.points) :=
  GeneralForms.RealMap (A.stack.Tangent x) (E.fiber (A.stack.complexPoints.obj x))

def linearAt (E : System A) (ω : Form A E) (x : A.points) : Covector E x :=
  letI := Module.restrictScalars ℝ ℂ ((A.stack.toAtlas E).fiber (A.stack.asVertex.obj x))
  letI := Module.restrictScalars ℝ ℂ (E.fiber (A.stack.complexPoints.obj x))
  letI := IsScalarTower.restrictScalars ℝ ℂ ((A.stack.toAtlas E).fiber (A.stack.asVertex.obj x))
  letI := IsScalarTower.restrictScalars ℝ ℂ (E.fiber (A.stack.complexPoints.obj x))
  (((A.stack.fromAtlas E).app (A.stack.complexPoints.obj x)).restrictScalars ℝ).comp
    ((ω (A.liftIndex x)).val ((A.part (A.liftIndex x)).atlas.vertex (A.liftPoint x)))

theorem evaluate_coordinates (E : System A) (ω : Form A E) (x : A.points)
    (v : A.stack.Tangent x) :
    evaluate E ω x (A.tangentCoordinates x v) = linearAt E ω x v := by
  rw [evaluate,A.evalJet_coordinates]
  rfl

theorem evaluate_linear (E : System A) (ω : Form A E) (x : A.points) :
    ∃ L : Covector E x, ∀ v, evaluate E ω x (A.tangentCoordinates x v) = L v :=
  ⟨linearAt E ω x,evaluate_coordinates E ω x⟩

variable (f : Map A D Z) (E : System Z) (ss : E.Semisimple) (ω : Form Z E)
    (hω : Canonical E ss ω)

theorem pullback_linear_of_form (d : D.points) (x : A.points) :
    ∃ L : Covector (E.pull (atPoint f d)) x, ∀ v,
      pullback f E ω d x (A.tangentCoordinates x v) = L v := by
  obtain ⟨g,h⟩ := has_germ f x d
  let z := Stack.value (asMap f) (A.stack.equivalence.inverse.obj x)
    (D.stack.equivalence.inverse.obj d)
  let α := Stack.compareAt (asMap f) x d
  let M := Z.stack.toAtlas E
  let y := Z.stack.complexPoints.obj (value f x d)
  let R := ((Z.stack.fromAtlas E).app y).comp (M.parallel α).toLinearMap
  let := Module.restrictScalars ℝ ℂ (M.fiber (Z.stack.dm.atlas.vertex z))
  let := Module.restrictScalars ℝ ℂ (E.fiber y)
  have := IsScalarTower.restrictScalars ℝ ℂ (M.fiber (Z.stack.dm.atlas.vertex z))
  have := IsScalarTower.restrictScalars ℝ ℂ (E.fiber y)
  let b := (ω z.1).val ((Z.part z.1).atlas.vertex z.2)
  refine ⟨(R.restrictScalars ℝ).comp
    (b.comp ((fderiv ℂ g.φ 0).restrictScalars ℝ).toLinearMap),fun v => ?_⟩
  rw [pullback,evaluate,differential_on_chart f x d g h v,Z.evalJet_exchange]
  rfl

def transportCovector {M N : System A} (P : M.Flat N) (x : A.points) (L : Covector M x) :
    Covector N x :=
  letI := Module.restrictScalars ℝ ℂ (M.fiber (A.stack.complexPoints.obj x))
  letI := Module.restrictScalars ℝ ℂ (N.fiber (A.stack.complexPoints.obj x))
  letI := IsScalarTower.restrictScalars ℝ ℂ (M.fiber (A.stack.complexPoints.obj x))
  letI := IsScalarTower.restrictScalars ℝ ℂ (N.fiber (A.stack.complexPoints.obj x))
  ((P.app (A.stack.complexPoints.obj x)).restrictScalars ℝ).comp L

def pullbackAt (d : D.points) (x : A.points) : Covector (E.pull (atPoint f d)) x :=
  Stack.pullOnPoints (asMap f) E ω d (A.stack.complexPoints.obj x)

include hω in
theorem pullback_linear (d : D.points) (x : A.points) :
    ∃ L : Covector (E.pull (atPoint f d)) x, ∀ v,
      pullback f E ω d x (A.tangentCoordinates x v) = L v :=
  ⟨pullbackAt f E ω d x,coordinates f E ss ω hω d x⟩

include hω in
theorem pullback_linear_family (d : D.points) :
    ∃ L : ∀ x : A.points, Covector (E.pull (atPoint f d)) x, ∀ x v,
      pullback f E ω d x (A.tangentCoordinates x v) = L x v :=
  ⟨pullbackAt f E ω d,coordinates f E ss ω hω d⟩

include hω in
theorem pullbackAt_transport {d d' : D.points} (γ : D.stack.Path d d') :
    pullbackAt f E ω d' = fun x =>
      transportCovector (parallel f E γ) x (pullbackAt f E ω d x) := by
  funext x
  apply LinearMap.ext
  intro v
  change pullbackAt f E ω d' x v = (parallel f E γ).app (A.stack.complexPoints.obj x)
    (pullbackAt f E ω d x v)
  erw [← coordinates f E ss ω hω,← coordinates f E ss ω hω,lemma_4_1 f E ss ω hω γ]
  rfl

theorem pullbackAt_harmonic (d : D.points) (a : E.H) :
    pullbackAt f E (harmonic E ss a) d = linearAt (E.pull (atPoint f d))
      (harmonic (E.pull (atPoint f d)) (semisimple f E ss d) (E.pullH (atPoint f d) a)) := by
  funext x
  apply LinearMap.ext
  intro v
  erw [← coordinates f E ss _ ⟨a,rfl⟩,canonical f E ss d a,evaluate_coordinates]

end LeanK6.Divisibility.Algebraic.Fibered.PositiveFormStack.Points
end
