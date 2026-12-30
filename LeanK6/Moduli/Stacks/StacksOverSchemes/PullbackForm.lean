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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Evaluation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v

namespace PositiveFormStack.Points
open Orbifold

variable {A D Z : PositiveFormStack.{u,v}} (f : Map A D Z) (E : System Z)
    (ss : E.Semisimple) (ω : Form Z E) (hω : Canonical E ss ω) {d d' : D.points}
    (γ : D.stack.Path d d')

def IsPullback (d : D.points) (η : Form A (E.pull (atPoint f d))) : Prop :=
  ∀ (x : A.points) (u : A.tangent x), evaluate _ η x u =
    evaluate E ω (value f x d) (differential f x d u)

theorem isPullback_iff (d : D.points) (η : Form A (E.pull (atPoint f d))) :
    IsPullback f E ω d η ↔ evaluate _ η = pullback f E ω d := by
  constructor
  · exact fun h => funext fun x => funext (h x)
  · exact fun h x u => congrFun (congrFun h x) u

theorem isPullback_unique (d : D.points) {η θ : Form A (E.pull (atPoint f d))}
    (h : IsPullback f E ω d η) (k : IsPullback f E ω d θ) : η = θ :=
  evaluate_ext fun x u => (h x u).trans (k x u).symm

include hω in
theorem exists_pullForm (d : D.points) : ∃! η, IsPullback f E ω d η := by
  obtain ⟨a,rfl⟩ := hω
  have h := (isPullback_iff f E _ d _).mpr (canonical f E ss d a).symm
  exact ⟨_,h,fun _ k => isPullback_unique f E _ d k h⟩

def pullForm (d : D.points) : Form A (E.pull (atPoint f d)) :=
  (exists_pullForm f E ss ω hω d).exists.choose

theorem pullForm_spec (d : D.points) : IsPullback f E ω d (pullForm f E ss ω hω d) :=
  (exists_pullForm f E ss ω hω d).exists.choose_spec

theorem pullForm_evaluate (d : D.points) :
    evaluate _ (pullForm f E ss ω hω d) = pullback f E ω d :=
  (isPullback_iff f E ω d _).mp (pullForm_spec f E ss ω hω d)

theorem pullForm_harmonic (d : D.points) (a : E.H) :
    pullForm f E ss (harmonic E ss a) ⟨a,rfl⟩ d =
      harmonic _ (semisimple f E ss d) (E.pullH (atPoint f d) a) := by
  apply evaluate_injective
  rw [pullForm_evaluate]
  exact canonical f E ss d a

theorem pullForm_lift (d : D.points) (a : E.H) :
    pullForm f E ss (harmonic E ss a) ⟨a,rfl⟩ d =
      ((family f).lift (D.stack.complexPoints.obj d)).pull E ss a := by
  rw [pullForm_harmonic, harmonic_model]
  exact (((family f).lift (D.stack.complexPoints.obj d)).canonical E ss a).symm

theorem pullForm_canonical (d : D.points) :
    Canonical _ (semisimple f E ss d) (pullForm f E ss ω hω d) := by
  obtain ⟨a,rfl⟩ := hω
  exact ⟨_,pullForm_harmonic f E ss d a⟩

end PositiveFormStack.Points


end LeanK6.Divisibility.Algebraic.Fibered
end
