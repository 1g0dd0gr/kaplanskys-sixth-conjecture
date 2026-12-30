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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.StrongTransformations

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory Opposite Bicategory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v

structure StackOnSite (J : GrothendieckTopology Site) where
  F : Base ⥤ᵖ Cat.{v,u}
  fibers : Diagram.Groupoids F
  descent : F.IsStack J

namespace StackOnSite
variable {J : GrothendieckTopology Site} (X Y : StackOnSite.{u,v} J)

def space : Space.{u,v} := Diagram.space X.F X.fibers

theorem coherent : X.space.Coherent := Diagram.coherent X.F X.fibers

def morphism (α : Pseudofunctor.StrongTrans X.F Y.F) : Space.Morphism X.space Y.space :=
  Diagram.morphism X.fibers Y.fibers α

end StackOnSite

end LeanK6.Divisibility.Algebraic.Fibered
end

