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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Main
public import LeanK6.Moduli.Stacks.StacksOverSchemes.ProductUniversal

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

namespace StackOnSite

variable {J : GrothendieckTopology Site} {X Y : StackOnSite.{u,v} J}
    (h : X = Y) (D : StackOnSite.{u,v} J)

def forgetTo : Pseudofunctor.StrongTrans (Diagram.product X.F D.F) Y.F :=
  h ▸ (Diagram.productFst X.F D.F : Pseudofunctor.StrongTrans (Diagram.product X.F D.F) X.F)

def copyPoint (x : X.space.fiber ℂ) : Y.space.fiber ℂ := h ▸ x

def copyJet (x : X.space.fiber ℂ) (v : Deformation.Classes x) :
    Deformation.Classes (copyPoint h x) := by
  subst Y
  exact v

variable (x : X.space.fiber ℂ) (d : D.space.fiber ℂ)

theorem forgetTo_point :
    ((X.pairMap D Y (forgetTo h D)).map ℂ).obj (x,d) = copyPoint h x := by
  subst Y
  rfl

theorem forgetTo_jet (v : Deformation.Classes x) (w : Deformation.Classes d) :
    (forgetTo_point h D x d ▸ (X.pairMap D Y (forgetTo h D)).pushJet v w :
        Deformation.Classes (copyPoint h x)) = copyJet h x v := by
  subst Y
  induction v using Quotient.inductionOn with
  | _ a =>
    induction w using Quotient.inductionOn with
    | _ b =>
      let P := X.pairMap D X (forgetTo rfl D)
      change (P.pushDeformation a b).classOf = a.classOf
      apply (Deformation.eq_iff _ _).mpr
      refine ⟨𝟙 a.obj,?_⟩
      change (X.space.pull _).map (𝟙 a.obj) ≫ a.base = (𝟙 _ ≫ 𝟙 _) ≫ a.base
      rw [CategoryTheory.Functor.map_id,Category.comp_id]

end StackOnSite

end LeanK6.Divisibility.Algebraic.Fibered
end
