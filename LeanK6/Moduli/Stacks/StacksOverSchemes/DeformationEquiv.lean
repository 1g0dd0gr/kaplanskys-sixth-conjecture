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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Deformation
public import LeanK6.Moduli.Stacks.StacksOverSchemes.DualLift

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

namespace SmoothProperEtaleStack
open Formal

variable (T : SmoothProperEtaleStack.{u,v}) {i : T.I} {x : T.X.space.fiber ℂ}
    {p : (T.part i).U.C} (e : (T.rep i).chart.atlas.obj p ⟶ x)

theorem deform_surjective : Function.Surjective ((T.rep i).chart.deform e) := by
  intro d
  refine Quotient.inductionOn d fun w => ?_
  obtain ⟨j,z,⟨φ⟩⟩ := T.atlas.dual w.obj
  have eq := T.distinct ℂ i j p (Affine.push π z)
    (e ≫ inv w.base ≫ inv ((T.X.space.pull π).map φ) ≫ (T.chart j).a.base π z)
  subst j
  exact (T.rep i).chart.lift_deformation e w z φ

def deformationEquiv : Infinitesimal p ≃ Deformation.Classes (X := T.X.space) x :=
  Equiv.ofBijective ((T.rep i).chart.deform e)
    ⟨(T.rep i).chart.deform_injective e,T.deform_surjective e⟩

def tangentEquiv :
    (T.part i).U.tangentSpace p ≃ Deformation.Classes (X := T.X.space) x :=
  (Affine.jetEquiv p).trans (T.deformationEquiv e)

end SmoothProperEtaleStack

namespace PositiveFormStack

variable (T : PositiveFormStack.{u,v}) (x : T.points)

abbrev liftIndex : T.I := (T.stack.equivalence.inverse.obj x).1

abbrev liftPoint : (T.part (T.liftIndex x)).Obj := (T.stack.equivalence.inverse.obj x).2

def liftIso : (T.rep (T.liftIndex x)).chart.atlas.obj
    ((T.part (T.liftIndex x)).point (T.liftPoint x)) ⟶ x :=
  T.stack.equivalence.counitIso.hom.app x

abbrev tangent (x : T.points) := Deformation.Classes (X := T.X.space) x

def chartTangentEquiv :
    (T.part (T.liftIndex x)).U.tangentSpace ((T.part (T.liftIndex x)).point (T.liftPoint x)) ≃
      T.tangent x :=
  T.toSmoothProperEtaleStack.tangentEquiv (T.liftIso x)

end PositiveFormStack


end LeanK6.Divisibility.Algebraic.Fibered
end
