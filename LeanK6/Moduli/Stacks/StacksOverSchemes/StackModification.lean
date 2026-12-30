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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Change
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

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

variable {A D Z : Stack.{u,v}} {f g : Map A D Z}

open Bicategory

abbrev TwoCell (f g : Map A D Z) := Pseudofunctor.StrongTrans.Modification f g

def modification (p : TwoCell f g) :
    Modification (A.onAlgebras D Z f) (A.onAlgebras D Z g) where
  map K := (p.app (Diagram.atRing K)).toNatTrans
  base {K L} _ _ _ _ φ x := by
    let ψ := Diagram.arrow φ
    have h : p.app (Diagram.atRing K) ▷ Z.X.F.map ψ ≫ (g.naturality ψ).inv =
        (f.naturality ψ).inv ≫ (A.X.product D.X).F.map ψ ◁ p.app (Diagram.atRing L) := by
      rw [← cancel_mono (g.naturality ψ).hom,Category.assoc,Category.assoc,
        Iso.inv_hom_id,Category.comp_id,p.naturality,Iso.inv_hom_id_assoc]
    exact congrArg (fun r => Cat.Hom₂.toNatTrans r |>.app x) h

def induced (p : TwoCell f g) : (present f).family ⟶ (present g).family :=
  change (modification p) (model f) (model g)


end Stack

end LeanK6.Divisibility.Algebraic.Fibered
end
