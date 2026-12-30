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

public import LeanK6.Moduli.Stacks.DisjointUnions.Family

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Orbifold.Coproduct
open CategoryTheory

variable {ι : Type} (A : ι → Atlas)
    {Y : Type} [Category.{0} Y] {B : Type} [Category.{0} B]

def combineTrans {F G : ∀ i, (A i).Orb ⥤ Y} (p : ∀ i, F i ⟶ G i) :
    combine A F ⟶ combine A G :=
  CategoryTheory.Functor.whiskerLeft (split A)
    (CategoryTheory.Sigma.natTrans (F := CategoryTheory.Sigma.desc F)
      (G := CategoryTheory.Sigma.desc G) p)

def parametricTrans {F G : ∀ i, B ⥤ (A i).Orb ⥤ Y} (p : ∀ i, F i ⟶ G i) :
    parametric A F ⟶ parametric A G where
  app b := combineTrans A fun i => (p i).app b
  naturality {b c} f := by
    ext x
    obtain ⟨i,x,rfl⟩ := all_objects A x
    exact NatTrans.congr_app ((p i).naturality f) x

variable {δ ζ : Type} (D : δ → Atlas) (Z : ζ → Atlas)
    {k l : ι → δ → ζ}
    {S : ∀ i j, (D j).Orb ⥤ (A i).Orb ⥤ (Z (k i j)).Orb}
    {T : ∀ i j, (D j).Orb ⥤ (A i).Orb ⥤ (Z (l i j)).Orb}

def slicesTrans (p : ∀ i j,
    S i j ⋙ (CategoryTheory.Functor.whiskeringRight _ _ _).obj (embed Z (k i j)) ⟶
      T i j ⋙ (CategoryTheory.Functor.whiskeringRight _ _ _).obj (embed Z (l i j))) :
    slices A D Z k S ⟶ slices A D Z l T :=
  combineTrans D fun j => parametricTrans A fun i => p i j

theorem slicesTrans_app (p : ∀ i j,
    S i j ⋙ (CategoryTheory.Functor.whiskeringRight _ _ _).obj (embed Z (k i j)) ⟶
      T i j ⋙ (CategoryTheory.Functor.whiskeringRight _ _ _).obj (embed Z (l i j)))
    {i : ι} {j : δ} (d : (D j).Orb) (x : (A i).Orb) :
    ((slicesTrans A D Z p).app ((embed D j).obj d)).app ((embed A i).obj x) =
      ((p i j).app d).app x := rfl

end LeanK6.Divisibility.Orbifold.Coproduct
end
