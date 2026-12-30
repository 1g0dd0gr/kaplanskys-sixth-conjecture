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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Lemma41
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Compare
public import LeanK6.Moduli.Stacks.Presentations.Comparison
public import LeanK6.Moduli.Stacks.DisjointUnions.Comparison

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

abbrev Models := ∀ i j, Model f i j

def fromModels (M : Models f) : SmoothProperMetricStack.Map A.dm D.dm Z.dm where
  target i j := (M i j).k
  alg i j := (A.onAlgebras D Z f).present (A.chart i) (D.chart j)
    (Z.chart (M i j).k) (M i j).cover

theorem from_chosen : fromModels f (model f) = present f := rfl

variable {f} {g : Map A D Z} (η : Modification (A.onAlgebras D Z f) (A.onAlgebras D Z g))
    {i : A.geo.I} {j : D.geo.I}

include η in
theorem same_target (R : Model f i j) (S : Model g i j) : R.k = S.k := by
  obtain ⟨a⟩ := A.geo.inhabited i
  obtain ⟨b⟩ := D.geo.inhabited j
  let x := Morphism.base (A.part i) (D.part j) (a,b)
  obtain ⟨p,h⟩ := R.cover.surj x
  obtain ⟨q,k⟩ := S.cover.surj x
  exact Z.geo.disjoint _ _ (R.cover.z.map p) (S.cover.z.map q)
    (R.cover.iso.app p ≫ η.component (A.chart i).atlas (D.chart j).atlas _ _ (h.trans k.symm) ≫
      inv (S.cover.iso.app q))

def localFamily (R : Model f i j) : (D.part j).atlas.Orb ⥤ (A.part i).atlas.Orb ⥤ Z.Orb :=
  ((A.onAlgebras D Z f).present (A.chart i) (D.chart j) (Z.chart R.k) R.cover).family
    (A.geo.kahler i) (D.geo.kahler j) ⋙
      (CategoryTheory.Functor.whiskeringRight _ _ _).obj (Z.dm.includePart R.k)

def localChange (η : Modification (A.onAlgebras D Z f) (A.onAlgebras D Z g))
    (R : Model f i j) (S : Model g i j) : localFamily R ⟶ localFamily S := by
  have h := same_target η R S
  obtain ⟨k,R⟩ := R
  obtain ⟨l,S⟩ := S
  change k = l at h
  subst l
  exact CategoryTheory.Functor.whiskerRight
    ((η.present (A.chart i) (D.chart j) (Z.chart k) R S).compare (A.geo.kahler i) (D.geo.kahler j))
    ((CategoryTheory.Functor.whiskeringRight _ _ _).obj (Z.dm.includePart k))

def change (η : Modification (A.onAlgebras D Z f) (A.onAlgebras D Z g)) (M : Models f) (N : Models g) :
    (fromModels f M).family ⟶ (fromModels g N).family :=
  Orbifold.Coproduct.slicesTrans A.dm.charts D.dm.charts Z.dm.charts
    (k := (fromModels f M).target) (l := (fromModels g N).target)
    (S := (fromModels f M).parts) (T := (fromModels g N).parts)
    (fun i j => localChange η (M i j) (N i j))


end Stack

end LeanK6.Divisibility.Algebraic.Fibered
end
