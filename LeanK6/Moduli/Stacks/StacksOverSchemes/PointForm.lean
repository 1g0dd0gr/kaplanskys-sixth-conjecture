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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Trajectory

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

namespace Stack

variable {A D Z : Stack.{u,v}} (f : Map A D Z)

open Orbifold

abbrev Tangent (T : Stack.{u,v}) (x : T.points) :=
  (T.part (T.equivalence.inverse.obj x).1).V

variable (E : LocalSystem Z.Orb) (ss : E.Semisimple) (ω : Z.OneForm E)
    (hω : Z.Canonical E ss ω) {d d' : D.points} (γ : D.Path d d')

def pullAt (d : D.points) (x : A.points) (v : A.Tangent x) :
    E.fiber (Z.asVertex.obj (stackValue f x d)) :=
  let y := A.equivalence.inverse.obj x
  E.parallel (compareAt f x d)
    (pullback f E ω (D.asVertex.obj d) y.1 ((A.part y.1).atlas.vertex y.2) v)

theorem parallel_identification (x : A.points)
    (v : E.fiber ((slice f (D.asVertex.obj d)).obj (A.asVertex.obj x))) :
    E.parallel (imagePath f x γ) (E.parallel (compareAt f x d) v) =
      E.parallel (compareAt f x d') ((parallel f E γ).app (A.asVertex.obj x) v) := by
  rw [← E.parallel_comp,imagePath,IsIso.hom_inv_id_assoc,E.parallel_comp]
  rfl

include hω

theorem lemma_4_1_at (x : A.points) (v : A.Tangent x) :
    pullAt f E ω d' x v = E.parallel (imagePath f x γ) (pullAt f E ω d x v) := by
  unfold pullAt
  rw [lemma_4_1 f E ss ω hω γ]
  exact (parallel_identification f E γ x _).symm

theorem automorphism (g : d ⟶ d) (x : A.points) (v : A.Tangent x) :
    E.parallel (Z.asVertex.map (stackArrow f (𝟙 x) g)) (pullAt f E ω d x v) =
      pullAt f E ω d x v := by
  rw [← imagePath_arrow]
  exact (lemma_4_1_at f E ss ω hω (D.asVertex.map g) x v).symm

end Stack

end LeanK6.Divisibility.Algebraic.Fibered
end
