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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Formula
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Change
public import Mathlib.CategoryTheory.Functor.Currying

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


namespace Diagram
open Bicategory Pseudofunctor
variable {F G H : Base ⥤ᵖ Cat.{v,u}}

def switch (F G : Base ⥤ᵖ Cat.{v,u}) (r : Base) :
    (product G F).obj r ⥤ (product F G).obj r :=
  (CategoryTheory.Prod.snd (G.obj r) (F.obj r)).prod'
    (CategoryTheory.Prod.fst (G.obj r) (F.obj r))

def swap (a : StrongTrans (product F G) H) : StrongTrans (product G F) H where
  app r := (switch F G r ⋙ (a.app r).toFunctor).toCatHom
  naturality {r s} f :=
    Cat.Hom.isoMk (CategoryTheory.Functor.isoWhiskerLeft (switch F G r)
      (Cat.Hom.toNatIso (a.naturality f)))
  naturality_naturality {r s f g} η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [show η = 𝟙 f from Subsingleton.elim _ _, (product G F).map₂_id,H.map₂_id,
      id_whiskerRight,whiskerLeft_id,Category.id_comp,Category.comp_id]
  naturality_id r := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact congrArg (fun α => α.toNatTrans.app ((switch F G r).obj x)) (a.naturality_id r)
  naturality_comp {r s t} f g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact congrArg (fun α => α.toNatTrans.app ((switch F G r).obj x)) (a.naturality_comp f g)

end Diagram

def PairMap.swap {X Y Z : Space.{u,v}} (F : PairMap X Y Z) : PairMap Y X Z where
  map K := (CategoryTheory.Prod.snd _ _).prod' (CategoryTheory.Prod.fst _ _) ⋙ F.map K
  base φ := CategoryTheory.Functor.whiskerLeft
    ((CategoryTheory.Prod.snd _ _).prod' (CategoryTheory.Prod.fst _ _)) (F.base φ)
  unit x := F.unit (x.2,x.1)
  chain φ ψ x := F.chain φ ψ (x.2,x.1)

namespace Stack
variable {A D Z : Stack.{u,v}} (f : A.Map D Z)

def swap : D.Map A Z := Diagram.swap f

theorem swap_onAlgebras : D.onAlgebras A Z (swap f) = (A.onAlgebras D Z f).swap := rfl

def total : A.Orb × D.Orb ⥤ Z.Orb :=
  CategoryTheory.Functor.uncurry.obj (present f).family.flip

end Stack

namespace PositiveFormStack
variable {A D Z : PositiveFormStack.{u,v}} (f : A.Map D Z)

def swap : D.Map A Z := Stack.swap (asMap f)

def total : A.stack.Orb × D.stack.Orb ⥤ Z.stack.Orb := Stack.total (asMap f)

end PositiveFormStack

end LeanK6.Divisibility.Algebraic.Fibered
end
