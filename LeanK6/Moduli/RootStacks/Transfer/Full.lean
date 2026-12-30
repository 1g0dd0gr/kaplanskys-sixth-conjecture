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
public import LeanK6.Moduli.RootStacks.Transfer.Equation
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Main

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 9500
set_option synthInstance.maxHeartbeats 135000

namespace LeanK6.Divisibility.RootTransfer
open Filter Topology Metric
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal


open CategoryTheory Orbifold Uniformization
open scoped CategoryTheory.Prod
open Algebraic Algebraic.Fibered Algebraic.Fibered.PositiveFormStack.Points

universe u v

variable {A D Z : PositiveFormStack.{u,v}} (f : A.Map D Z) (i : A.I)

theorem on_points (E : System Z) (s : E.Semisimple) (a : E.H)
    {d e : D.points} (γ : D.stack.Path d e) :
    Equation (A.stack.dm.normal i) E a
      (Functor.whiskerLeft ((model A).proj i) (Stack.complexTrajectory (PositiveFormStack.asMap f) γ)) := by
  obtain ⟨P,h,_,_,eq,_⟩ := full_statement f E s (harmonic E s a) ⟨a,rfl⟩ γ
  rw [pullForm_harmonic,pullForm_harmonic,harmonic_model,harmonic_model] at eq
  refine ⟨(model A).part _ (semisimple f E s d) i,
    (model A).part _ (semisimple f E s e) i,?_⟩
  obtain ⟨b,rfl⟩ := E.class_surjective a
  intro x v
  have t := DFunLike.congr_fun (congrFun (congrArg Subtype.val (congrFun eq i)) x) v
  refine t.trans ?_
  exact h (A.stack.toPoint (((model A).proj i).obj x)) _

end LeanK6.Divisibility.RootTransfer
end
