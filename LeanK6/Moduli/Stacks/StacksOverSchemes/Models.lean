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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Representatives
public import LeanK6.Moduli.Stacks.StacksOverSchemes.ComplexRestriction
public import LeanK6.Moduli.Stacks.Uniformization.ChangeModel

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

namespace PositiveFormStack.Points
open Orbifold

def atlasModel (A : MetricPresentation) : Uniformization.Model A.Orb where
  I := A.I
  chart := A.charts
  normal := A.normal
  proj := A.includePart
  full := Coproduct.embedFull A.charts
  covers x := by
    obtain ⟨i,u,h⟩ := Coproduct.all_objects A.charts x
    exact ⟨i,u,⟨eqToHom h⟩⟩

def atlasSlice {A D Z : MetricPresentation} (m : SmoothProperMetricStack.Map A D Z)
    (j : D.I) (y : (D.charts j).Orb) :
    (atlasModel A).Slice (atlasModel Z) (m.fiber ((D.includePart j).obj y)) := fun i =>
  { target := m.target i j
    map := (m.parts i j).obj y
    analytic := (m.alg i j).regular (A.metric i) (D.metric j) (Z.metric (m.target i j)) y
    square := {
      app x := 𝟙 _
      naturality := by
        intro x z u
        rw [Category.comp_id,Category.id_comp]
        exact (m.on_source i j y u).symm } }

def model (A : PositiveFormStack.{u,v}) : Uniformization.Model A.stack.ComplexOrb :=
  (atlasModel A.stack.dm).change A.stack.complexEquivalence.symm

variable {A D Z : PositiveFormStack.{u,v}}

def chartLift (f : Map A D Z) (d : D.points) (i : A.I) :
    (model A).Lift (model Z) (atPoint f d) i :=
  let j := D.liftIndex d
  let y := (D.part j).atlas.vertex (D.liftPoint d)
  Uniformization.Model.Slice.change (g := atPoint f d) A.stack.complexEquivalence.symm
    (atlasSlice (Stack.present (asMap f)) j y) Z.stack.complexEquivalence.symm
    (Stack.restrictionMate (asMap f) d) i

end PositiveFormStack.Points

end LeanK6.Divisibility.Algebraic.Fibered
end
