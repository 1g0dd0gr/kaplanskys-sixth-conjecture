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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Models
public import LeanK6.Moduli.Stacks.Uniformization.HolomorphicFamily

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

def family : (model A).HolomorphicFamily D.stack.ComplexOrb (model Z) where
  map := Stack.complexMap (asMap f)
  lift d := chartLift f (D.stack.toPoint d)

theorem harmonic_model (a : E.H) :
    harmonic E ss a = (model Z).harmonic E ss a := by
  obtain ⟨b,rfl⟩ := E.class_surjective a
  rfl

theorem parallel_at (x : A.points) (v : E.fiber (Z.stack.complexPoints.obj (value f x d))) :
    (parallel f E γ).app (A.stack.complexPoints.obj x) v =
      E.parallel ((Stack.complexMap (asMap f)).map
        (𝟙 (A.stack.complexPoints.obj x) ×ₘ D.stack.complexPath γ)) v := rfl

theorem prism (a : E.H) :
    (parallel f E γ).pushH (E.pullH (atPoint f d) a) = E.pullH (atPoint f d') a :=
  Stack.complex_prism (asMap f) E γ a

include ss in
theorem semisimple (d : D.points) : (E.pull (atPoint f d)).Semisimple :=
  ((family f).lift (D.stack.complexPoints.obj d)).semisimple E ss

include hω in
theorem coordinates (d : D.points) (x : A.points) (v : A.stack.Tangent x) :
    pullback f E ω d x (A.tangentCoordinates x v) =
      Stack.pullOnPoints (asMap f) E ω d (A.stack.complexPoints.obj x) v :=
  congrArg ((Z.stack.fromAtlas E).app (Z.stack.complexPoints.obj (value f x d)))
    (pull_coordinates f (Z.stack.toAtlas_semisimple E ss) ω
      ((canonical_iff E ss ω).mp hω) x d v)

theorem atlasSlice_pull {A D Z : MetricPresentation} (m : SmoothProperMetricStack.Map A D Z)
    (j : D.I) (y : (D.charts j).Orb) (E : LocalSystem Z.Orb) (ss : E.Semisimple) (a : E.H) :
    (atlasSlice m j y).pull E ss a = m.pullForm E ss a ((D.includePart j).obj y) := by
  funext i
  apply Subtype.ext
  funext x
  apply LinearMap.ext
  intro v
  have h := m.pull_component E ss a i j y x
  exact (E.parallel_id _ _).trans (DFunLike.congr_fun h.symm v)

theorem pull_on_atlas (d : D.points) (a : E.H) :
    ((family f).lift (D.stack.complexPoints.obj d)).pull E ss a =
      A.stack.dm.coefficientMap (Stack.restrictionChange (asMap f) E d)
        ((Stack.present (asMap f)).pullForm (Z.stack.toAtlas E)
          (Z.stack.toAtlas_semisimple E ss) (classEquiv E a) (D.stack.asVertex.obj d)) := by
  let m := Stack.present (asMap f)
  let j := D.liftIndex d
  let y := (D.part j).atlas.vertex (D.liftPoint d)
  funext i
  apply Subtype.ext
  funext x
  apply LinearMap.ext
  intro v
  have h := Uniformization.Model.Slice.evaluate_change (g := atPoint f d)
    A.stack.complexEquivalence.symm (atlasSlice m j y) Z.stack.complexEquivalence.symm
    (Stack.restrictionMate (asMap f) d) E ss (Z.stack.toAtlas_semisimple E ss) a i x v
  rw [atlasSlice_pull] at h
  exact h

theorem standard_on_atlas (d : D.points) (a : E.H) :
    harmonic (E.pull (atPoint f d)) (semisimple f E ss d) (E.pullH (atPoint f d) a) =
      A.stack.dm.coefficientMap (Stack.restrictionChange (asMap f) E d)
        ((Stack.present (asMap f)).pullForm (Z.stack.toAtlas E)
          (Z.stack.toAtlas_semisimple E ss) (classEquiv E a) (D.stack.asVertex.obj d)) := by
  rw [harmonic_model, ← pull_on_atlas]
  exact (((family f).lift (D.stack.complexPoints.obj d)).canonical E ss a).symm

theorem canonical (d : D.points) (a : E.H) :
    pullback f E (harmonic E ss a) d =
      evaluate (E.pull (atPoint f d)) (harmonic (E.pull (atPoint f d)) (semisimple f E ss d)
        (E.pullH (atPoint f d) a)) := by
  funext x u
  obtain ⟨v,rfl⟩ := (A.tangentCoordinates x).surjective u
  rw [coordinates f E ss _ ⟨a,rfl⟩,Stack.pullOnPoints_at,standard_on_atlas f E ss d a]
  unfold evaluate
  rw [A.evalJet_coordinates]
  unfold Stack.pullAt Stack.pullback harmonic
  rw [(Stack.present (asMap f)).pullback_harmonic]
  exact (Stack.restrictionChange_app (asMap f) E d (A.stack.complexPoints.obj x)
    (((Stack.present (asMap f)).pullForm (Z.stack.toAtlas E) (Z.stack.toAtlas_semisimple E ss)
      (classEquiv E a) (D.stack.asVertex.obj d) (A.liftIndex x)).val
        ((A.part _).atlas.vertex (A.liftPoint x)) v)).symm

end PositiveFormStack.Points


end LeanK6.Divisibility.Algebraic.Fibered
end
