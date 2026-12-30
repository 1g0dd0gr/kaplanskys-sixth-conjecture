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

public import LeanK6.Moduli.RootStacks.Permutations.Models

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


namespace Switch

variable {A D Z : Type} [Category.{0} A] [Category.{0} D] [Groupoid.{0} Z]
    {F : D ⥤ A ⥤ Z} {G : A ⥤ D ⥤ Z} (η : F ⟶ G.flip)

theorem total_natural {d d' : D} {a a' : A} (q : d ⟶ d') (p : a ⟶ a') :
    ((F.obj d).map p ≫ (F.map q).app a') ≫ (η.app d').app a' =
      (η.app d).app a ≫ (G.obj a).map q ≫ (G.map p).app d' := by
  have h : (F.map q).app a' ≫ (η.app d').app a' = (η.app d).app a' ≫ (G.obj a').map q :=
    NatTrans.congr_app (η.naturality q) a'
  have k : (F.obj d).map p ≫ (η.app d).app a' = (η.app d).app a ≫ (G.map p).app d :=
    (η.app d).naturality p
  rw [Category.assoc,h,← Category.assoc,k,Category.assoc,← (G.map p).naturality q]

def totalIso :
    CategoryTheory.Functor.uncurry.obj G.flip ≅
      ((CategoryTheory.Prod.snd D A).prod' (CategoryTheory.Prod.fst D A)) ⋙
        CategoryTheory.Functor.uncurry.obj F.flip :=
  Iso.symm (NatIso.ofComponents (fun x => asIso ((η.app x.1).app x.2))
    (fun u => total_natural η u.1 u.2))

end Switch

def Stack.swapIso {A D Z : Stack.{u,v}} (f : A.Map D Z) :
    total (swap f) ≅ ((CategoryTheory.Prod.snd _ _).prod' (CategoryTheory.Prod.fst _ _)) ⋙ total f :=
  Switch.totalIso (swapComparison f)

namespace PositiveFormStack
variable {A D Z : PositiveFormStack.{u,v}} (f : A.Map D Z)

def swapIso :
    total (swap f) ≅ ((CategoryTheory.Prod.snd _ _).prod' (CategoryTheory.Prod.fst _ _)) ⋙ total f :=
  Stack.swapIso (asMap f)

end PositiveFormStack

end LeanK6.Divisibility.Algebraic.Fibered
end
